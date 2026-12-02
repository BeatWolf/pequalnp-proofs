import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128864__k13_aux

open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def Zcd (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
lemma ZX {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
lemma Zjv {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (Zcd d) b a := by
  rcases ZX h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, Zcd, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
lemma Zod {u d} (h : allowed u d) : allowed u (Zcd d) ∧ Zcd (Zcd d) = d := by
  rcases ZX h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def ZS (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ ZS u target k (insert (bin d a b) U)
lemma ZS.stop {u} {target : Sig} (hp : proper target) : ZS u target 0 {target} := ⟨rfl, hp⟩
lemma ZS.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : ZS u target k (insert (bin d a b) U)) :
    ZS u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
lemma ZS.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), ZS u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (ZS.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : ZS u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (ZS.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : ZS u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma Zdq {u target k S} (h : ZS u target k S) : ∀ a ∈ S, proper a := by
  induction h using ZS.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma Zoe {u target k S} (h : ZS u target k S) : S.card ≤ k + 1 := by
  induction h using ZS.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma Zap (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma ZaC (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma Zai (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma Zas (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
lemma Zao {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
lemma ZbF (a : Sig) : nrm false a = a := rfl
lemma ZrI (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, Zai, Bool.not_true]
lemma Zof {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
lemma Zjw (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
lemma ZkA (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, Zai, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, Zjw]
lemma Zcj {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
lemma ZkO {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact Zcj h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
lemma ZaS (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
lemma Zog (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply Zao
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, ZaS, ha, hb, Zas, Zai, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def ZaI (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma Zjx (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Zao <;> intro i <;>
    simp only [Zas, Zap, ZaC, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma Zpq : neg zero = one ∧ neg one = zero := by decide
private lemma ZcD {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma ZkB {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := Zjx a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := Zjx b
  by_cases he : a = b
  · subst b
    left
    rcases ZX hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases ZcD ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases ZX hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases ZX hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases ZcD hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases ZX hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases ZX hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
lemma Zdr (a : Sig) : nrm true a ≠ one := by
  intro h
  have := ZrI a
  rw [h, ZaC] at this
  exact Bool.noConfusion this
lemma ZhD {u w a b} (d : Bool) (ha : ZaI u w a) (hb : ZaI u w b) :
    ZaI u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := ZkB (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold ZaI
    simp only [ZbF] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := Zog d a b
    unfold ZaI
    rw [eq]
    exact ZkB e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨Zdr a, Zdr b⟩)
lemma ZaU {u w} {v : Sig} (h : v = zero ∨ v = one) : ZaI u w v := by
  refine Or.inr fun hp => ?_
  have := ZkO hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma ZcU {u} (w : List Sig) (i : Nat) : ZaI u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact ZaU (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
lemma Zpr {w a} (h : ZaI true w a) : ZaI true w (neg a) := by
  unfold ZaI
  rwa [ZkA]
def ZM (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma Zps (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ZM g = false) :
    ZaI u (w.map (nrm u)) (gv w g) ∨ (ZM g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : ZaI u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply Zao
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, ZaS, ZaC, Bool.and_true]; simp only [ite_true, ZaS, Zap, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (ZaU (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (ZcU w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact ZhD d (ZcU w i) (ZcU w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact ZaU (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, Zpq]))
    | cons i l => exact Zpr (ZcU w i)
private lemma Zoh {u target} {w : List Sig} {z : Sig} {k S c} (h : ZS u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ ZS u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := Zdq h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : ZS u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, ZS.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma Zoi (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (Zap _).symm
  | some a => rfl
private lemma ZrJ (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, Zoi]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact ZaC _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [ZaS]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact Zap _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [ZaS]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [Zai, Zap]
    | cons a l => exact Zai _ _
private lemma Zjy (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, ZrJ i g w (hg g (List.mem_cons_self ..))]
abbrev ZA (R : Type) := R → Bool
def inv {R} (a : ZA R) : ZA R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : ZA R) : ZA R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : ZA R) : ZA R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def ZC {R} (a : ZA R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : ZA R) : Nat := by
  classical exact if ZC a then 1 else 0
noncomputable def mass {R} (xs : List (ZA R)) : Nat := (xs.map cost).sum
def Zo {R} (u : Bool) (pool : List (ZA R)) (v : ZA R) : Prop :=
  v ∈ pool ∨ ZC v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (ZA R)) := ∀ a ∈ xs, Zo u pool a
def ZI {R} (u : Bool) (roots : List (ZA R)) : Nat → List (ZA R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (ZA R)) (a b : ZA R), ZI u roots p bank ∧ Zo u bank a ∧
      Zo u bank b ∧ c = combine op a b :: bank
lemma ZI.start {R u} {roots : List (ZA R)} : ZI u roots 0 roots := rfl
lemma ZI.two {R u} {roots : List (ZA R)} {p bank a b} (op : Bool) (h : ZI u roots p bank)
    (ha : Zo u bank a) (hb : Zo u bank b) : ZI u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
lemma ZI.ind {R u} {roots : List (ZA R)} {motive : ∀ p bank, ZI u roots p bank → Prop}
    (start : motive 0 roots ZI.start)
    (two : ∀ {p bank a b} (op : Bool) (h : ZI u roots p bank) (ha : Zo u bank a)
      (hb : Zo u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (ZI.two op h ha hb))
    {p bank} (h : ZI u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : ZA R) : Nat → List (ZA R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : ZA R) (rest : List (ZA R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
lemma Run.stop {R u} {goal : ZA R} : Run u goal 0 [goal] := List.Perm.refl _
lemma Run.perm {R u} {goal : ZA R} {s : Nat} {xs zs : List (ZA R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
lemma Run.two {R u} {goal : ZA R} {s : Nat} {a b : ZA R} {rest : List (ZA R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
lemma Run.ind {R u} {goal : ZA R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
lemma Zbk {R} (a : ZA R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
lemma ZhE {R} (a : ZA R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
lemma Zax {R} {a : ZA R} (h : ZC a) : ZC (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
lemma ZaQ {R} (a : ZA R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
lemma Zdx {R} (a : ZA R) : cost (inv a) = cost a := by
  have : ZC (inv a) ↔ ZC a := ⟨fun h => ZaQ a ▸ Zax h, Zax⟩
  by_cases h : ZC a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬ZC (inv a) from fun x => h (this.mp x), ite_false]
lemma ZaT {R u} {bank : List (ZA R)} {a} (hu : u = true) (h : Zo u bank a) : Zo u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (ZaQ a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (Zax h))
  · exact Or.inl h
lemma ZiA {R} {a b : ZA R} (op) (h : ZC a) (g : ZC b) : ZC (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
lemma ZiB {R u} (op) {a b : ZA R} {bank}
    (h : ZC a ∨ ZC b) (ha : Zo u bank a) (hb : Zo u bank b) : Zo u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
lemma ZaD {R u} {bank v} (w : ZA R) (h : Zo u bank v) : Zo u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
lemma ZkP {R u} (roots : List (ZA R)) {p bank a b} (op) (hp : ZI u roots p bank)
    (ha : Zo u bank a) (hb : Zo u bank b) :
    ∃ q next, ZI u roots q next ∧ Zo u next (combine op a b) ∧
      (∀ v, Zo u bank v → Zo u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : ZC a ∨ ZC b
  · refine ⟨p, bank, hp, ZiB op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : ZC a <;> by_cases cb : ZC b
    · simp only [cost, ca, cb, ZiA op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬ZC a := fun h => c (Or.inl h)
    have cb : ¬ZC b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, ZI.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => ZaD _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
lemma ZdG {R u} {bank : List (ZA R)} {d a b} (hd : allowed u d) (ha : Zo u bank a) (hb : Zo u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Zo u bank x ∧ Zo u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases ZX hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, ZaT hu hb, rfl, Zdx b⟩
  · exact ⟨false, inv a, b, rfl, ZaT hu ha, hb, Zdx a, rfl⟩
lemma Zds {R u} (roots : List (ZA R)) {p bank a b} (d) (hd : allowed u d) (hp : ZI u roots p bank)
    (ha : Zo u bank a) (hb : Zo u bank b) :
    ∃ q next, ZI u roots q next ∧ Zo u next (comb d a b) ∧
      (∀ v, Zo u bank v → Zo u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := ZdG hd ha hb
  rw [e, ← cx, ← cy]
  exact ZkP roots op hp hx hy
lemma Zay {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
lemma contraction {R u} {goal : ZA R} (nc : ¬ZC goal) {s ws}
    (h : Run u goal s ws) (roots : List (ZA R)) {p bank}
    (hp : ZI u roots p bank) (hs : supply u bank ws) :
    ∃ q next, ZI u roots q next ∧ Zo u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := Zds roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases Zay hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Zay hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := ZhE a (kept kb b rest) ka
    have hlen' := ZhE b rest kb
    rw [Zbk] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [Zbk, Zbk]
    omega
def observe (a : Sig) : ZA Row := fun r => bit r a
def table (f : ZA Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
lemma Zaz (f : ZA Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
lemma Zbn (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact Zaz (observe v) ⟨j, hj⟩
lemma ZiC (f : ZA Row) : observe (table f) = f := by funext r; exact Zaz f r
lemma ZkC (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact Zai _ _
lemma Zgu (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, Zas, comb]; split_ifs <;> rfl
lemma Zck {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
lemma ZaE {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
lemma ZaR (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma ZaJ (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
lemma Zpt {u} {T : Sig} {k S} (h : ZS u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using ZS.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := ZaE kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := ZaE ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [ZaR, ZaR, er]
      exact ZaJ a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, Zck, Zck, Zgu] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
lemma Zoj (f : ZA Row) : table (inv f) = neg (table f) := by
  rw [← Zbn (neg (table f)), ZkC, ZiC]
lemma Zku (d : Bool) (f g : ZA Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply Zao; intro r; rw [Zaz, ZaS, Zaz, Zaz]; cases d <;> rfl
lemma Zbo {u} {bank : List (ZA Row)} {a} (h : Zo u bank a) :
    ZaI u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply ZaU
    cases b
    · exact Or.inl (Zao fun i => (Zaz _ i).trans (Zap i).symm)
    · exact Or.inr (Zao fun i => (Zaz _ i).trans (ZaC i).symm)
  · have := Zoj a
    refine Or.inl ?_
    rw [← ZkA, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
lemma Zgv {u} {roots : List (ZA Row)} {p bank}
    (h : ZI u roots p bank) {T k S} (run : ZS u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ ZS u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using ZI.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, Zku] at sub
    have rep := ZhD d (Zbo ha) (Zbo hb)
    obtain ⟨k', S', hk, run', sub'⟩ := Zoh (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def Zac (a : Sig) : Bool := !(bit 0 a)
lemma ZrK {u} {w : List Sig} (h : w.all Zac = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact Zof (by have hw := List.all_eq_true.mp h a ha; simp only [Zac, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
lemma ZkQ {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : Zac T = true) (nR : roots.all Zac = true)
    (h : ZI u (roots.map observe) p bank) (hit : Zo u bank (observe T)) :
    ∃ k S, k ≤ p ∧ ZS u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := Zbo hit
  rw [Zbn] at hm
  unfold ZaI at hm
  rw [Zof (by simp only [Zac, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := Zgv h (ZS.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, Zbn, List.map_id']
  rw [e, ZrK nR] at hs
  exact hs
lemma ZaZ {u T k S} (h : ZS u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using ZS.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [Zas, Zas, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
lemma Zjz {u T k S} (h : ZS u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := ZaZ h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
lemma ZcE {u T k S} (h : ZS u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using ZS.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [Zas] at hp hn
      subst none
      rcases ZX hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def ZqT (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, ZI u (roots.map observe) p bank → Zo u bank (observe T) → L ≤ p
def ZF (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬ZS u T k S
def ZcG (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
lemma Zdy {u roots T L} (hp : proper T) (nT : Zac T = true) (nR : roots.all Zac = true)
    (essential : ∀ a ∈ roots, ZcG T roots a)
    (noRun : ZF u T L roots.toFinset) : ZqT u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := ZkQ hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact Zjz run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
lemma Zba {v : Sig} (hv : proper v) : ¬ZC (observe v) := by
  rintro ⟨b, h⟩
  have hr : ZaI false [] v := by
    apply ZaU
    cases b
    · exact Or.inl (Zao fun i => (congrFun h i).trans (Zap i).symm)
    · exact Or.inr (Zao fun i => (congrFun h i).trans (ZaC i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
lemma Zok (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
lemma ZkR (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def ZcH (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
lemma ZG (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
lemma ZP (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
lemma Zam (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
lemma ZaV (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
lemma nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
lemma ZaK (w p : Nat) : ZcH w (Nat.pow 2 p) = w.testBit p := by
  unfold ZcH
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [ZP, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [ZP, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
lemma Zgw (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply Zao; intro r; rw [Zas, ZG, ZG, ZG]
  by_cases h0 : o = 0
  · subst h0; exact ZP a b _
  by_cases h1 : o = 1
  · subst h1; exact Zam a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [ZaV, ZP]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [ZaV, ZP]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
lemma Zpu (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
lemma Zol : W full = one := by
  apply Zao; intro r; rw [ZG, ZaC]; revert r; decide +kernel
lemma ZcV {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def Zaf (R : List Nat) : List Sig := R.map fun i => W (xN i)
def ZN (u : Bool) (R : List Nat) (T L : Nat) : Prop := ZqT u (Zaf R) (W T) L
def Zv (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (Zaf R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev Zzm (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ Zac (W T) = true ∧ (Zaf R).Nodup ∧ (Zaf R).all Zac = true ∧
  (∀ a ∈ Zaf R, ZcG (W T) (Zaf R) a) ∧ proper (W T)
lemma ZbG {T R E} (h : Zv T R E = true) : Zzm T R := by
  simp only [Zv, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ Zaf R, ZcG (W T) (Zaf R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [ZG, ZG]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [ZG, ZG]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (ZG 0 T).trans h0; simp only [Zac, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (ZG 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [Zac, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, Zap, Zap] at hd; exact hd rfl
      · intro hh; rw [hh, ZaC, ZaC] at hd; exact hd rfl
lemma Zzn {u T R E K} (hB : Zv T R E = true) (h : ZF u (W T) K (Zaf R).toFinset) :
    ZN u R T (K + 1) := by
  have b := ZbG hB
  exact Zdy b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
lemma Zbr : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def Zaj (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
lemma Zbl {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
lemma Zom {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (Zaj ws a b d ka kb).length ≤ cap →
      ZF u T (cap - 1) (Zaj ws a b d ka kb).toFinset) :
    ZF u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using ZS.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := Zdq tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, Zbl (hn.erase _) b, Zbl hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [ZaR, ZaR, er, he, her]
      exact ZaJ a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := ZaE kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (Zaj ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, ZaE ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (Zaj ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := Zoe tail
    have len : (Zaj ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def Zcl (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def Zaa (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def ZR (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def ZZ (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
lemma Zcm (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((ZZ rest a b z ka kb).map W).toFinset = (Zaa rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [ZZ, Zaa, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
lemma ZdH (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (ZZ rest a b z ka kb).length = (Zaa rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [ZZ, Zaa, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
lemma ZkS {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ ZZ rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [ZZ, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
lemma ZhF {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (Zaa rest a b z ka kb).Nodup) :
    ((ZZ rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((ZZ rest a b z ka kb).map W).toFinset.card = (Zaa rest a b z ka kb).length := by
    rw [Zcm, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, ZdH]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
lemma ZbA : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (ZbA h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
lemma ZjA {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
lemma ZhG {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := ZjA h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => ZcV (h2 x hx) (h2 y hy) e⟩
def Zr (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, ZF u (W T) k (s.map W).toFinset
lemma Zq (u T k) : Zr u T k [] := fun _ h => by cases h
private lemma Zat {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || ZR z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || ZR z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact Zol))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
lemma Zs {u R T E K W'} (hB : Zv T R E = true) (hI : Zr u T K W')
    (h : W'.contains (R.map xN) = true) : ZN u R T (K + 1) := by
  apply Zzn hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [Zaf, List.map_map, Function.comp_def] using this
def Zn {R S : Type} (rows : S → R) (a : ZA R) : ZA S := fun r => a (rows r)
lemma ZiD {R S : Type} (rows : S → R) (k : Bool) (a : ZA R) (ws) :
    (kept k a ws).map (Zn rows) = kept k (Zn rows a) (ws.map (Zn rows)) := by cases k <;> rfl
lemma Zbp {R S : Type} (rows : S → R) (d) (a b : ZA R) :
    Zn rows (comb d a b) = comb d (Zn rows a) (Zn rows b) := by unfold comb; split_ifs <;> rfl
lemma ZjB {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (Zn rows goal) s (ws.map (Zn rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, ZiD, Zbp] at ih ⊢; exact Run.two op hd ka kb ih
lemma ZdI {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬ZC (Zn rows goal)) {roots : List (ZA S)} {p bank L}
    (hp : ZI u roots p bank) (hs : supply u bank (ws.map (Zn rows)))
    (hl : ∀ q bs, ZI u roots q bs → Zo u bs (Zn rows goal) → L ≤ q) :
    L + mass (ws.map (Zn rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (ZjB rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev ZB := Nat × Nat × List Nat × Bool
def Zc (u : Bool) (R : List Nat) (T : Nat) (s : ZB) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ Zaf R, Zo u (roots.map observe) (Zn f (observe a))) ∧
    ¬ZC (Zn f (observe (W T))) ∧
    ∀ p bank, ZI u (roots.map observe) p bank → Zo u bank (Zn f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def ZdJ : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && ZdJ xs
lemma Zon {l : List Nat} (h : ZdJ l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [ZdJ, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def Zbs : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => Zbs vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
lemma Zcn (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
lemma Zpv (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    Zbs vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
lemma ZbB (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (Zbs vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [Zbs, ih _ _ hni, Zam, Zcn, decide_eq_false hne, Bool.and_false, Bool.or_false]
lemma ZjC (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (Zbs vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [Zbs, List.getElem_cons_zero]
      rw [ZbB vs _ _ v hv_not, Zam, Zcn, hw v (List.mem_cons_self ..), ZkR, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [Zbs, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [Zam, Zcn, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def ZjD (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  ZdJ vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := Zbs vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
lemma Zk {u R T E R' E' G d L vs w flip} (_hB : Zv T R E = true) (hB' : Zv G R' E' = true)
    (hL : ZN u R' G L) (h : ZjD u R T R' G d vs w flip = true) : Zc u R T (d, L, vs, flip) := by
  have b' := ZbG hB'
  simp only [ZjD, Zok, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := Zon hnd
  let f : Row → Row := fun r => ⟨Zbs vs w r.val, Zpv vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := ZG _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ Zaf R, Zo u ((Zaf R').map observe) (Zn f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : Zn f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, ZG, Zbr ⟨vs[j], hi6⟩ (f r), Zbr ⟨j, hj6⟩ r]
        exact ZjC vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : Zn f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, Zbr ⟨i, hi6⟩ (f r)]
        exact ZbB vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, Zaf R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : Zn f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, ZG]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact Zba b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : Zn f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, ZG]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => Zba b'.2.2.2.2.2 (by rw [← ZaQ (observe (W G))]; exact Zax hc)
  · cases flip
    · have obs : Zn f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, ZG]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : Zn f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, ZG]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := ZaT hu ha
      rw [ZaQ] at ha'
      exact hL p bank hrp ha'
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def ZjE (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => ZjE u (bif Zcl u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def ZjF (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : ZA Row := Zn f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (ZA Row)) (P : List Nat) : Prop := ∀ v ∈ P, Zo u bank (RF f v)
lemma ZbC (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := ZG _ _
lemma Zgx {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [ZG] at h; rw [ZbC, ZbC]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
lemma Zgy {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [ZbC]; exact Nat.zero_testBit _
lemma Zoo {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
lemma Zwj {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [ZG] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [ZbC, ZbC]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
lemma ZkT {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : ZC (RF f v) := by
      rw [← Zgx dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, Zgy]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, Zoo dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
lemma Zzo {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Zo u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← Zgx dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, Zgy]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, Zoo dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, Zwj dom] at e
    have e' := ZaT hu e; rwa [ZaQ] at e'
lemma Zop {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : Zcl u o = true) (hr : ZI u roots p bank) (hP : PS u f bank P)
    (ha : Zo u bank (RF f a)) (hb : Zo u bank (RF f b)) :
    ∃ next, ZI u roots (p + 1) next ∧ PS u f next P ∧ Zo u next (RF f (nb o a b)) ∧ ∀ v, Zo u bank v → Zo u next v := by
  obtain ⟨e, he, heq⟩ := Zpu u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [Zgw, heq, Zgu, Zbp]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := ZdG (d := e) he ha hb
  refine ⟨_, ZI.two op hr hx hy, fun v hv => ZaD _ (hP v hv), ?_, fun v hv => ZaD _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
lemma ZkD {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Zo u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, Zgy⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
lemma Zoq {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : ZI u roots p bank)
    (hP : PS u f bank P) : ∃ next, ZI u roots (p + cs.length) next ∧ PS u f next (ZjE u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, ZI u roots (p + 1) next ∧ PS u f next (bif Zcl u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : Zcl u c.1
      · refine ⟨_, ZI.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => ZaD _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := Zop c.1 _ _ ho hr hP (ZkD hP c.2.1) (ZkD hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev Zad := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def ZaF (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then ZaF u d P vs (Nat.add acc 1)
    else if avD u d P m then ZaF u d P vs acc
    else none
def ZbH (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def Zgz (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : Zad) : Bool :=
  match ZaF u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
lemma ZbD {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Zo u bank (RF f v) :=
  Zzo dom hP (by simpa only [av, avD] using h)
lemma Zbt {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), ZaF u d P l acc = some s0 →
      (∀ v ∈ l, Zo u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [ZaF, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold ZaF at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := Zbt dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact ZbD dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := Zbt dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ZbD dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
lemma ZkE {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, Zbk]; exact Nat.add_le_add (ZkT dom v) ih
lemma ZhH {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (ZA Row)) :
    ZbH d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [ZbH, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (ZkT dom a) _
lemma ZkF (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((Zaa rest a b z ka kb).map observe).map (Zn f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [Zaa, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def Zco (u : Bool) (_R : List Nat) (T : Nat) (c : Zad) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (ZA Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬ZC (Zn f (observe (W T))) ∧ ZI u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, ZI u (roots.map observe) p bank → Zo u bank (Zn f (observe (W T))) → c.2.1 ≤ p
lemma Zor {u R T c k rest a b o ka kb} (hc : Zco u R T c) (ho : Zcl u o = true)
    (nd : (Zaa rest a b (nb o a b) ka kb).Nodup)
    (h : Zgz u k rest a b (nb o a b) ka kb c = true) :
    ZF u (W T) k (Zaa rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold Zgz at h
  cases hr0 : ZaF u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := Zbt dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (ZbH c.1 ka a + ZbH c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = ZbH c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = ZbH c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', ZI u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Zo u bank' (RF f (nb o a b)) ∧
        (∀ v, Zo u bank v → Zo u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (ZbH c.1 ka a + ZbH c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := Zop o a b ho hr hP (ZbD dom hP ha') (ZbD dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, ZbD dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((Zaa rest a b (nb o a b) ka kb).map observe).map (Zn f)) := by
      rw [ZkF]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Zo u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact ZbD dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact ZbD dom r2 (hka rfl)
        · exact kb' v hv
    have bound := ZdI f (Zpt run _ nd rfl) nc r1 supp lo
    rw [ZkF, Zbk] at bound
    have m1 := ZhH dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := ZhH dom kb b (rest.map (RF f))
    have m3 := ZkE dom rest
    have m4 := ZkT dom (nb o a b)
    omega
def ZK (u : Bool) (Z : List ZB) (c : Nat × List (Nat × Nat × Nat)) : Zad :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, ZjE u (ZjF s.1 s.2.2.1) c.2)
lemma Zt {u R T} {Z : List ZB} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, Zc u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (ZK u Z), Zco u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (ZjF (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [Zgx dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := Zoq q.2 (ZI.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [ZK, Nat.zero_add] using b1, b2, lo⟩
def Zbe (_l : List Nat) (v : Nat) : Nat := v
lemma Zos : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (Zbe l a) = W (Zbe l b) → W a = W b := by
  intro l hl a b h
  exact h
def ZiE (_T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && l.isEmpty
lemma ZkU {u T k} (l : List Nat) (hT : ZiE T l = true) (s : List Nat)
    (h : ZF u (W T) k ((s.map (Zbe l)).map W).toFinset) : ZF u (W T) k (s.map W).toFinset := by
  rw [show (s.map (Zbe l)) = s from List.map_id s] at h
  exact h
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Empty
abbrev KwM := Empty
def Zw (q : KwD) : KwM := q
def ZkV (_T : Nat) (_q : KwD) : Bool := false
def Zot (_l : List Nat) (_q : KwM) : Bool := false
lemma Zpw {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : ZkV T q = true) (h : Zot l (Zw q) = true) : ZF false (W T) k (l.map W).toFinset := by
  cases q
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
lemma ZcF (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
lemma ZgA (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := ZcF (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
lemma Zbf {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
lemma ZaL (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := ZgA b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
lemma Zdt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
lemma ZjG {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [ZP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
lemma Zdu {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← ZjG hv]
  rw [ZaL, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
lemma Zbb {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def ZT (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (ZT N m) (Nat.pow 2 N))
lemma ZcI (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (ZT N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [ZT, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := ZcI N m x hx
    change x * (1 + ZT N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (ZT N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * ZT N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + ZT N m * x * 2 ^ N < 2 ^ N + ZT N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = ZT N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * ZT N m + 1) * 2 ^ N := by rw [Nat.mul_comm (ZT N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
lemma ZcJ (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (ZT N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (ZT N (m + 1)) = 2 ^ N * Nat.mul x (ZT N m) + x := by
      change x * (1 + ZT N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (ZT N m)]
      rw [Nat.mul_comm (ZT N m) x, Nat.mul_comm (x * ZT N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact ZcJ N m x hx i' j (by omega) hj
def Zag (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif ZcH w m then blkM else 0) (Nat.mul (Zag blkM pow2N w ms) pow2N)
lemma ZjH (N w : Nat) : ∀ P : List Nat,
    Zag (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, Zag, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := ZjH N w ps
    simp only [List.map_cons, Zag, List.length_cons, Nat.succ_mul, ZaK]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change Zag (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
lemma ZjI (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (Zag (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, Zag, Zam, ZaK]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (Zag (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (Zag (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show Zag (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          Zag (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (Zag (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show Zag (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        Zag (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact ZjI N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def ZO (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif ZcH w m then 1 else 0) (Nat.mul (ZO w ms) 2)
lemma Zcc (w : Nat) : ∀ Q : List Nat, ZO w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, ZO, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := Zcc w qs
    simp only [List.map_cons, ZO, List.length_cons, Nat.pow_succ, ZaK]
    change ((bif w.testBit q then 1 else 0) ||| (ZO w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
lemma Zdv (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (ZO w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, ZO, Zam, ZaK]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (ZO w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (ZO w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show ZO w (qs.map (Nat.pow 2)) * 2 = ZO w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (ZO w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show ZO w (qs.map (Nat.pow 2)) * 2 = ZO w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact Zdv w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
lemma ZgB {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    ZF uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := Zbb hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := ZcE run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [ZG]; exact hpi.2) (by rw [ZG]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [ZG] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := ZaZ run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [ZG, ZG, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [ZG, ZG]; exact hw0 x hx
def Zcp : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: Zcp 15 [x] xs
  | n + 1, acc, x :: xs => Zcp n (x :: acc) xs
def Zf (l : List α) : List (List α) := Zcp 16 [] l
lemma Zou {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ Zcp k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold Zcp at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold Zcp at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold Zcp at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
lemma Zov {l b : List α} {x : α} (hb : b ∈ Zf l) (hx : x ∈ b) : x ∈ l := by
  rcases Zou hb hx with h | h
  · cases h
  · exact h
def Zbu (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
lemma ZcK {l : List α} {i : Nat} {x : α} (h : Zbu (Zf l) i = some x) : x ∈ l := by
  unfold Zbu at h
  cases hb : nth (Zf l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact Zov (ZbA hb) (ZbA h)
abbrev ZH := List Zad × List KwD × List (List Nat) × List Nat × List Nat
def ZH.cuts (t : ZH) : List Zad := t.1
def ZH.kws (t : ZH) : List KwD := t.2.1
def ZH.perms (t : ZH) : List (List Nat) := t.2.2.1
def ZH.mts (t : ZH) : List Nat := t.2.2.2.1
def ZH.xts (t : ZH) : List Nat := t.2.2.2.2
def ZdK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List Zad)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match Zbu cuts i with
    | some c => Zgz u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match Zbu kwms (Nat.sub i n0) with
      | some q => Zot (ZZ rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), Zbu nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := ZZ rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => ZR w s) else kd.all (fun w => ZR (Zbe l w) s))
    | _, _ => false
def ZQ : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match ZQ ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def Zbv (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List Zad)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if ZdK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def ZY (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List Zad)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match Zbv u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match Zbv u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match Zbv u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  Zbv u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def ZaA (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List Zad)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || ZR z0 s then some hs
      else ZY true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || ZR z1 s then some hs1
      else ZY true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || ZR z2 s then some hs2
      else ZY true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || ZR z3 s then some hs3
    else ZY true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || ZR z0 s then some hs
      else ZY false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || ZR z1 s then some hs1
    else ZY false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def Zdz (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List Zad)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match ZaA u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => Zdz u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def ZgC (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List Zad)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match Zdz u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => ZgC u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def Zwk (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := Zag blkM pow2N w PM
  let vw := Nat.mul (ZO w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def ZkW (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List Zad)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(ZR T s)) then none
  else
    let winfo := s.map (Zwk u blkM pow2N repM allM PM QM)
    ZgC u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (ZQ winfo) 0 hs
def ZbI (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List Zad)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match ZkW u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => ZbI u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev ZE (u : Bool) (R : List Nat) (T : Nat) (t : ZH) : Prop :=
  (∀ c ∈ t.cuts, Zco u R T c) ∧ t.kws.all (ZkV T) = true ∧ t.perms.all (ZiE T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def ZdL (T : Nat) (t : ZH) : Bool :=
  t.kws.all (ZkV T) && t.perms.all (ZiE T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
lemma Zy {u R T t} (hc : ∀ c ∈ t.cuts, Zco u R T c) (h : ZdL T t = true) : ZE u R T t := by
  simp only [ZdL, Zok, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
lemma ZkX {u R T t k next o rest a b ja jb i} (ht : ZE u R T t)
    (hn : ∀ s ∈ next, ZF u (W T) k (s.map W).toFinset)
    (ho4 : Zcl u o = true) (nk : (Zaa rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ ZZ rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : ZdK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zw)) t.perms (Zf next) rest a b (nb o a b) ja jb i = true) :
    ZF u (W T) k (Zaa rest a b (nb o a b) ja jb).toFinset := by
  unfold ZdK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : Zbu (Zf next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ ZZ rest a b (nb o a b) ja jb, ZR (Zbe l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (ZbA hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [ZiE, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← Zcm]
          apply ZkU l hsym
          have hsub : (((ZZ rest a b (nb o a b) ja jb).map (Zbe l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((ZZ rest a b (nb o a b) ja jb).map (Zbe l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (Zbe l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, Zos l hlt5 he⟩
            exact hgen _ (ZhF nk)
          have hcard : (s.map W).toFinset.card ≤ (((ZZ rest a b (nb o a b) ja jb).map (Zbe l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (ZcK hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : Zbu (Zf (t.kws.map Zw)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← Zcm]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (ZcK hg)
          have hqok : ZkV T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (ZZ rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [ZdH]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [Zaa, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact Zpw (ZhF nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : Zbu (Zf t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact Zor (ht.1 q (ZcK hg)) ho4 nk hi
def ZaW (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def ZL (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
lemma ZdM (u : Bool) (P Q : List Nat) : ZL u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
lemma ZV {u P Q m1 m2 l1 l2} (h1 : ZL u P Q m1 l1) (h2 : ZL u P Q m2 l2) :
    ZL u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [Zam, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
lemma ZaB {u P Q x} (hx : ZaW u P Q x) : ZL u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
lemma ZrL (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (ZO w (Q.map (Nat.pow 2))) (ZT Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    ZaW u P Q (w, Zag (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (Zag (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (Zag (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := Zag (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (ZO w (Q.map (Nat.pow 2))) (ZT N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := ZjH N w P
  have hvw : vw < 2 ^ (M * N) := ZcI N M (ZO w (Q.map (Nat.pow 2))) (Zcc w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact Zdt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := ZjI N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [ZcJ N M (ZO w (Q.map (Nat.pow 2))) (Zcc w Q) i j hi hj, Zdv w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, Zdu hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, ZP, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, ZaV, etu, etv']
    simp only [↓reduceIte]
lemma ZhI (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, ZaW u P Q x) →
    ZL u P Q ((ZQ ws).headD 0) (ws.map Prod.fst)
  | [], _ => ZdM u P Q
  | x :: xs, hxs => by
    have ih := ZhI u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := ZaB (hxs x (List.mem_cons_self ..))
    unfold ZQ
    cases hs : ZQ xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [Zam, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact ZV hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using ZV hx ih
lemma ZdN {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    ZL u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
lemma ZdO {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    ZL u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ Zdt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [ZP, Zdu hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [ZaV, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
lemma Zaw (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (Zaa rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [Zaa, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
lemma Zcq {u : Bool} {R : List Nat} {T0 : Nat} {t : ZH} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : ZE u R T0 t) (hn : ∀ sx ∈ next, ZF u (W T0) k (sx.map W).toFinset)
    (ho4 : Zcl u o = true) (nk : (Zaa (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ ZZ (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : ZL u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (Zaa (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : Zbv u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zw)) t.perms (Zf next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    ZF u (W T0) k (Zaa (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold Zbv at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : ZdK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zw)) t.perms (Zf next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact ZkX ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact ZgB ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
lemma ZjJ {u : Bool} {R : List Nat} {T0 : Nat} {t : ZH} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : ZE u R T0 t) (hn : ∀ sx ∈ next, ZF u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : ZL u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : ZL u t.mts t.xts kaM [a]) (hkb : ZL u t.mts t.xts kbM [b])
    (hkz : ZL u t.mts t.xts kz [nb o a b])
    (hchk : ZY u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zw)) t.perms (Zf next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    ZF u (W T0) k (Zaa (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : Zcl u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [Zcl, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (Zaa (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := ZaE jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, ZaE ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases Zay hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases Zay h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ ZZ (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases ZkS hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold ZY at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := Zf t.cuts
  set kwms := Zf (t.kws.map Zw)
  set nx := Zf next
  set m0 := Nat.lor kRest kz
  cases h1 : Zbv u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : Zbv u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : Zbv u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact Zcq ht hn opk nk sub rlen_eq hfit (ZV hkR hkz) (Zaw (prefWs ++ bsWs) a b z false false) hchk
        · exact Zcq ht hn opk nk sub rlen_eq hfit (by have h := ZV (ZV hkR hkz) hkb; rwa [List.append_assoc] at h) (Zaw (prefWs ++ bsWs) a b z false true) h3
        · exact Zcq ht hn opk nk sub rlen_eq hfit (by have h := ZV (ZV hkR hkz) hka; rwa [List.append_assoc] at h) (Zaw (prefWs ++ bsWs) a b z true false) h2
        · exact Zcq ht hn opk nk sub rlen_eq hfit (by have h := ZV (ZV hkR hkz) (ZV hka hkb); rwa [List.append_assoc] at h) (Zaw (prefWs ++ bsWs) a b z true true) h1
lemma Zkv {u : Bool} {R : List Nat} {T : Nat} {t : ZH} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : ZE u R T t) (hn : ∀ sx ∈ next, ZF u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : ZaW u t.mts t.xts (a, ua, va, kaM)) (hb : ZaW u t.mts t.xts (b, ub, vb, kbM))
    (hkR : ZL u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : ZaA u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zw)) t.perms (Zf next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    ZF u (W T) k (Zaa (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    ZjJ ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (ZaB ha) (ZaB hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold ZaA at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZR (Nat.land a b) s then some hs
        else ZY false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zw)) t.perms (Zf next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := Zat hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZR (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := ZdN (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [ZP, ZP, Zam, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [ZP, ZP]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := Zat hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZR (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := ZdN (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [ZP, Zam, ZP, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [Zam, Zam]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZR (Nat.land a b) s then some hs
        else ZY true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zw)) t.perms (Zf next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZR (Nat.lor a b) s then some hs1
          else ZY true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zw)) t.perms (Zf next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || ZR (Nat.xor a (Nat.land a b)) s then some hs2
            else ZY true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zw)) t.perms (Zf next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := Zat hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZR (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := ZdO (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [ZP, ZP]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := Zat hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZR (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := ZdO (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [Zam, Zam]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := Zat hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || ZR (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := ZdO (u := true) (z := nb 2 a b) (@Zbf ua ub _ ha.1) (@Zbf va vb _ ha.2.1) (fun i j hi hj => by
              rw [ZaL, ZaL, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [ZaV, ZP, ZaV, ZP]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := Zat hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || ZR (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := ZdO (u := true) (z := nb 3 a b) (@Zbf ub ua _ hb.1) (@Zbf vb va _ hb.2.1) (fun i j hi hj => by
              rw [ZaL, ZaL, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [ZaV, ZP, ZaV, ZP]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
lemma ZkG {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List Zad)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, ZaW u P Q x) → ZL u P Q prefK prefWs →
    Zdz u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (ZQ ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      ZL u P Q kRest (pW ++ bW) ∧
      ZaA u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : ZaW u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, ZaW u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := ZhI u P Q tl htl
      unfold Zdz at hgo
      cases hst : ZQ tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), ZQ l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold ZQ; cases ZQ tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : ZQ (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold ZQ; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : ZL u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := ZV hkP hsf_cov
        cases hpk_eq : ZaA u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : ZL u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := ZV (ZaB hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : Zdz u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (ZQ tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
lemma ZrM {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List Zad)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, ZaW u P Q x) → ZL u P Q prefK prefWs →
    ZgC u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (ZQ ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        ZL u P Q kRest (pW ++ bW) ∧
        ZaA u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        ZL u P Q kRest (pW ++ bW) ∧
        ZaA u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : ZaW u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, ZaW u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold ZgC at hgo
      cases hst : ZQ tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), ZQ l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold ZQ; cases ZQ tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : ZQ (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold ZQ; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : Zdz u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : Zdz u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (ZQ tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ZkG tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ZkG tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : ZL u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := ZV (ZaB hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : ZgC u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (ZQ tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
lemma Zwl {u R T E t k next s hs hs_out} (hB : Zv T R E = true) (ht : ZE u R T t)
    (hn : ∀ sx ∈ next, ZF u (W T) k (sx.map W).toFinset)
    (h : ZkW u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZT t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (Zf t.cuts) (Zf (t.kws.map Zw)) t.perms (Zf next) s hs = some hs_out) :
    ZF u (W T) (k + 1) (s.map W).toFinset := by
  have b := ZbG hB
  unfold ZkW at h
  dsimp only at h
  cases hpre : asc s && !(ZR T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := ZhG ha
    have lt := (ZjA ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := ZcV (lt x hx) b.1 e; subst this
      have : ZR x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (Zwk u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (ZT t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, ZaW u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact ZrL u t.mts t.xts (lt w hw)
    apply Zom ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : ZgC u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zw)) t.perms (Zf next)
        s [] winfo s (ZQ winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := ZrM winfo s [] 0 hs hs_out hfst.symm hwinfo (ZdM u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        ZaW u t.mts t.xts (p1, u1, v1, k1) → ZaW u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        ZL u t.mts t.xts kRest (pW ++ bW) →
        ZaA u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zw)) t.perms (Zf next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        ZF u (W T) k (Zaa (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact Zkv ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold Zaj at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (Zgw d a c) fits
      have e : (Zaj (s.map W) (W a) (W c) d ka kb).toFinset = (Zaa (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold Zaj Zaa; rw [Zgw]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold Zaj at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := Zod hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [Zgw]; exact (Zjv hd _ _).symm) fits
      have e : (Zaj (s.map W) (W a) (W c) d ka kb).toFinset = (Zaa (pW ++ bW) c a (nb (Zcd d) c a) kb ka).toFinset := by
        unfold Zaj Zaa; rw [Zgw, Zjv hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
lemma ZcL {u R T E t k next} (hB : Zv T R E = true) (ht : ZE u R T t)
    (hn : ∀ sx ∈ next, ZF u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    ZbI u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZT t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (Zf t.cuts) (Zf (t.kws.map Zw)) t.perms (Zf next) Ws hs = true →
    Zr u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold ZbI at hl
    cases h1 : ZkW u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZT t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (Zf t.cuts) (Zf (t.kws.map Zw)) t.perms (Zf next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact Zwl hB ht hn h1
      · exact ZcL hB ht hn ss hs' hl st hst
def Zow (t : ZH) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (ZT t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def ZD (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : ZH)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List Zad)) (kwms : List (List KwM)) : Prop :=
  Zv T R E = true ∧ ZE u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = ZT t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = Zf t.cuts ∧ kwms = Zf (t.kws.map Zw)
lemma Zu {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : Zv T R E = true) (ht : ZE u R T t)
    (hc : Zow t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    ZD u R T E t n0 n1 blkM M N pow2N repM allM PM QM (Zf t.cuts) (Zf (t.kws.map Zw)) := by
  simp only [Zow, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
lemma Zi {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : ZD u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : Zr u T k next) (hnl : nl = next.length) (hnx : nx = Zf next)
    (h : ZbI u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    Zr u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact ZcL hB ht hI Wpart hs h
def ZdP (cs : List (List Nat)) (i : Nat) : Nat :=
  match Zbu cs i with | some v => v | none => 0
def ZjK : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: ZjK ws
def ZgD (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => ZgD v n (v :: acc)
def Zbw (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := ZdP pal b
      Zbw pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := ZdP pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        Zbw pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            Zbw pal prev n rest2 (ZgD prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else Zbw pal prev n rest (ZgD prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := ZdP pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            Zbw pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            Zbw pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            Zbw pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            Zbw pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def Zb (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  Zbw pal 0 tokens (ZjK ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def ZW : List Sig := Zaf [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (ZW.getD i.val zero)
lemma ZrN : List.ofFn (fun i : Fin 6 => ZW.getD i.val zero) = ZW := rfl
lemma sampled (r : Row) : List.ofFn (sample r) = ZW.map (bit r) := by rw [← ZrN, List.map_ofFn]; rfl
lemma Zox : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
lemma ZhJ (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (ZG r (xN 0)).trans (Zbr 0 r)
  | ⟨1, _⟩ => exact (ZG r (xN 1)).trans (Zbr 1 r)
  | ⟨2, _⟩ => exact (ZG r (xN 2)).trans (Zbr 2 r)
  | ⟨3, _⟩ => exact (ZG r (xN 3)).trans (Zbr 3 r)
  | ⟨4, _⟩ => exact (ZG r (xN 4)).trans (Zbr 4 r)
  | ⟨5, _⟩ => exact (ZG r (xN 5)).trans (Zbr 5 r)
lemma Zoy (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (ZhJ r)
  rw [he]; exact Zox r
lemma ZjL (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [ZG]; simp only [fOf, Zoy]
lemma ZkH (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates ZW).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← Zoi, Zjy _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def ZiF (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
lemma ZjM (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (ZiF b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [ZhJ]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
lemma Zkw (x : Fin 6 → Bool) :
    sample (ZiF (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [ZjM]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
lemma Zkx {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates ZW).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates ZW).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← Zkw x]
  change (C.wires (List.ofFn (sample (ZiF (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← ZkH C h C.output (ZiF (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', ZjL]
lemma Zoz (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
lemma ZaG (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact Zoz g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma Zbc (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, ZM g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [ZM, h, Bool.true_eq_false] at this
private lemma ZdQ (gs : List Gate) (h : gs.countP ZM = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ ZM g = true ∧
      (∀ x ∈ pre, ZM x = false) ∧ (∀ x ∈ post, ZM x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : ZM g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP ZM = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : ZM x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma ZbJ (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma ZbK (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma ZdR {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma Zbq (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma ZjN (gs : List Gate) :
    gs.countP ZM + gs.countP (fun q => !ZM q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases ZM g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def ZkY (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
def ZJ (T : Sig) : Nat → Nat → Nat → Finset Sig → Prop
  | 0, _, _, S => S = {T} ∧ proper T
  | n + 1, k, m, S => (S = {T} ∧ proper T) ∨
      (∃ (U : Finset Sig) (a b : Sig) (d : Nat), d < 2 ∧ 0 < k ∧ S = insert a (insert b U) ∧ proper a ∧ proper b ∧
        a ≠ b ∧ bin d a b ∉ insert a (insert b U) ∧ ZJ T n (k - 1) m (insert (bin d a b) U)) ∨
      (∃ (U : Finset Sig) (a : Sig), 0 < m ∧ S = insert a U ∧ proper a ∧ neg a ∉ insert a U ∧
        ZJ T n k (m - 1) (insert (neg a) U))
lemma ZJ.ind {T : Sig} {motive : Nat → Nat → Finset Sig → Prop}
    (stop : ∀ k m, proper T → motive k m {T})
    (two : ∀ {k m U a b d}, d < 2 → 0 < k → proper a → proper b → a ≠ b → bin d a b ∉ insert a (insert b U) →
      motive (k - 1) m (insert (bin d a b) U) → motive k m (insert a (insert b U)))
    (one : ∀ {k m U a}, 0 < m → proper a → neg a ∉ insert a U → motive k (m - 1) (insert (neg a) U) →
      motive k m (insert a U)) :
    ∀ {n k m S}, ZJ T n k m S → motive k m S := by
  intro n
  induction n with
  | zero => intro k m S h; obtain ⟨rfl, hp⟩ := h; exact stop k m hp
  | succ n ih =>
    intro k m S h
    rcases h with ⟨rfl, hp⟩ | ⟨U, a, b, d, hd, hk, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm, rfl, ha, hf, t⟩
    · exact stop k m hp
    · exact two hd hk ha hb hab hf (ih t)
    · exact one hm ha hf (ih t)
lemma ZJ.stop' {T : Sig} (n k m : Nat) (hp : proper T) : ZJ T n k m {T} := by
  cases n
  · exact ⟨rfl, hp⟩
  · exact Or.inl ⟨rfl, hp⟩
lemma ZJ.two' {T : Sig} {n k m U a b d} (hd : d < 2) (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hf : bin d a b ∉ insert a (insert b U)) (t : ZJ T n k m (insert (bin d a b) U)) :
    ZJ T (n + 1) (k + 1) m (insert a (insert b U)) :=
  Or.inr (Or.inl ⟨U, a, b, d, hd, Nat.succ_pos _, rfl, ha, hb, hab, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
lemma ZJ.one' {T : Sig} {n k m U a} (ha : proper a) (hf : neg a ∉ insert a U)
    (t : ZJ T n k m (insert (neg a) U)) : ZJ T (n + 1) k (m + 1) (insert a U) :=
  Or.inr (Or.inr ⟨U, a, Nat.succ_pos _, rfl, ha, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
lemma ZJ.mono {T : Sig} : ∀ {n k m S}, ZJ T n k m S → ∀ {k' m'}, k ≤ k' → m ≤ m' → ZJ T n k' m' S := by
  intro n
  induction n with
  | zero => intro k m S h k' m' _ _; exact h
  | succ n ih =>
    intro k m S h k' m' hk hm
    rcases h with h | ⟨U, a, b, d, hd, hk0, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm0, rfl, ha, hf, t⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨U, a, b, d, hd, by omega, rfl, ha, hb, hab, hf, ih t (by omega) hm⟩)
    · exact Or.inr (Or.inr ⟨U, a, by omega, rfl, ha, hf, ih t hk (by omega)⟩)
lemma ZJ.proper_mem {T : Sig} {n k m S} (h : ZJ T n k m S) : ∀ x ∈ S, proper x := by
  refine ZJ.ind (motive := fun _ _ S => ∀ x ∈ S, proper x) ?_ ?_ ?_ h
  · intro _ _ hp x hx; rw [Finset.mem_singleton.mp hx]; exact hp
  · intro k m U a b d _ _ ha hb _ _ ih x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hb
    · exact ih x (Finset.mem_insert_of_mem hx)
  · intro k m U a _ ha _ ih x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · exact ih x (Finset.mem_insert_of_mem hx)
lemma ZJ.size {T : Sig} {n k m S} (h : ZJ T n k m S) : S.card ≤ k + 1 := by
  refine ZJ.ind (motive := fun k _ S => S.card ≤ k + 1) ?_ ?_ ?_ h
  · intro _ _ _; simp only [Finset.card_singleton]; omega
  · intro k m U a b d _ hk _ _ _ hf ih
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
  · intro k m U a _ _ hf ih
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := U)
    omega
lemma ZJ.diff {T : Sig} {n k m S} (h : ZJ T n k m S) :
    ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a := by
  refine ZJ.ind (motive := fun _ _ S => ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a) ?_ ?_ ?_ h
  · intro _ _ _ r s hd; exact ⟨T, Finset.mem_singleton_self _, hd⟩
  · intro k m U a b d _ _ _ _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · by_cases ea : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), fun eb => hne ?_⟩
        rw [Zas, Zas, ea, eb]
      · exact ⟨a, Finset.mem_insert_self _ _, ea⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv), hne⟩
  · intro k m U a _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · refine ⟨a, Finset.mem_insert_self _ _, fun e => hne ?_⟩
      rw [Zai, Zai, e]
    · exact ⟨v, Finset.mem_insert_of_mem hv, hne⟩
def LeS (S : Finset Sig) (r s : Row) : Prop := ∀ e ∈ S, bit r e = true → bit s e = true
lemma ZcW {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2) {r s : Row}
    (h : LeS (insert a (insert b U)) r s) : LeS (insert (bin d a b) U) r s := by
  intro e he hr
  rcases Finset.mem_insert.mp he with rfl | he
  · have ha := h a (Finset.mem_insert_self _ _)
    have hb := h b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    rw [Zas] at hr ⊢
    have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl
    · simp only [ite_true, Bool.and_eq_true] at hr ⊢; exact ⟨ha hr.1, hb hr.2⟩
    · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true] at hr ⊢
      exact hr.imp ha hb
  · exact h e (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he)) hr
lemma ZJ.markov {T : Sig} {n k m S} (h : ZJ T n k m S) :
    (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False) := by
  refine ZJ.ind (motive := fun _ m S => (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False)) ?_ ?_ ?_ h
  · intro _ _ _
    refine ⟨fun _ r s hl hr => hl T (Finset.mem_singleton_self _) hr, ?_⟩
    intro _ r1 r2 _ _ h12 _ _ t1 t2 _ _
    rw [h12 T (Finset.mem_singleton_self _) t1] at t2; exact Bool.noConfusion t2
  · intro k m U a b d hd _ _ _ _ _ ih
    exact ⟨fun hm r s hl => ih.1 hm r s (ZcW hd hl),
      fun hm r1 r2 r3 r4 h12 h23 h34 => ih.2 hm r1 r2 r3 r4 (ZcW hd h12) (ZcW hd h23) (ZcW hd h34)⟩
  · intro k m U a hm0 _ _ ih
    refine ⟨fun hm => absurd hm (by omega), fun hm r1 r2 r3 r4 h12 h23 h34 t1 t2 t3 t4 => ?_⟩
    have m1 : m - 1 = 0 := by omega
    have mono := ih.1 m1
    have sub : ∀ {r s}, LeS (insert a U) r s → ∀ e ∈ U, bit r e = true → bit s e = true :=
      fun hl e he => hl e (Finset.mem_insert_of_mem he)
    have ha := fun {r s : Row} (hl : LeS (insert a U) r s) => hl a (Finset.mem_insert_self _ _)
    cases e2 : bit r2 a
    · have e1 : bit r1 a = false := by
        cases e1 : bit r1 a
        · rfl
        · have := ha h12 e1; rw [e2] at this; exact Bool.noConfusion this
      have l : LeS (insert (neg a) U) r1 r2 := by
        intro e he hr
        rcases Finset.mem_insert.mp he with rfl | he
        · rw [Zai, e2]; rfl
        · exact sub h12 e he hr
      have := mono r1 r2 l t1; rw [t2] at this; exact Bool.noConfusion this
    · have e3 : bit r3 a = true := ha h23 e2
      have l : LeS (insert (neg a) U) r3 r4 := by
        intro e he hr
        rcases Finset.mem_insert.mp he with rfl | he
        · rw [Zai, e3] at hr; exact Bool.noConfusion hr
        · exact sub h34 e he hr
      have := mono r3 r4 l t3; rw [t4] at this; exact Bool.noConfusion this
noncomputable def fmass (f : Row → Row) (S : Finset Sig) : Nat := ∑ s ∈ S, cost (Zn f (observe s))
lemma ZaX (f : Row → Row) (x : Sig) (V : Finset Sig) :
    fmass f (insert x V) ≤ cost (Zn f (observe x)) + fmass f V := by
  classical
  by_cases hx : x ∈ V
  · rw [Finset.insert_eq_of_mem hx]; omega
  · unfold fmass; rw [Finset.sum_insert hx]
lemma ZcM (f : Row → Row) {x : Sig} {V : Finset Sig} (hx : x ∉ V) :
    fmass f (insert x V) = cost (Zn f (observe x)) + fmass f V := by
  classical
  unfold fmass; rw [Finset.sum_insert hx]
lemma Zaq (f : Row → Row) (a : Sig) :
    Zn f (observe (neg a)) = inv (Zn f (observe a)) := by
  rw [ZkC]; rfl
lemma ZJ.contract {T : Sig} {n k m S} (h : ZJ T n k m S) (f : Row → Row)
    (nc : ¬ZC (Zn f (observe T))) :
    ∀ {roots : List (ZA Row)} {p bank}, ZI true roots p bank →
      (∀ s ∈ S, Zo true bank (Zn f (observe s))) →
      ∃ q next, ZI true roots q next ∧ Zo true next (Zn f (observe T)) ∧ q + fmass f S ≤ p + k := by
  refine ZJ.ind (motive := fun k _ S => ∀ {roots : List (ZA Row)} {p bank}, ZI true roots p bank →
      (∀ s ∈ S, Zo true bank (Zn f (observe s))) →
      ∃ q next, ZI true roots q next ∧ Zo true next (Zn f (observe T)) ∧ q + fmass f S ≤ p + k) ?_ ?_ ?_ h
  · intro k _ _ roots p bank hp hs
    refine ⟨p, bank, hp, hs T (Finset.mem_singleton_self _), ?_⟩
    unfold fmass; rw [Finset.sum_singleton]; simp only [cost, nc, ite_false]; omega
  · intro k m U a b d hd hk _ _ _ hf ih roots p bank hp hs
    have ha := hs a (Finset.mem_insert_self _ _)
    have hb := hs b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨q1, n1, r1, hz, inc, le1⟩ := Zds roots d (Or.inl hd) hp ha hb
    rw [← Zbp, ← Zgu] at hz le1
    have hs' : ∀ s ∈ insert (bin d a b) U, Zo true n1 (Zn f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hz
      · exact inc _ (hs s (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm)))
    obtain ⟨q, nx, r2, hT, le2⟩ := ih r1 hs'
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [ZcM f hu] at le2
    have m1 := ZaX f a (insert b U)
    have m2 := ZaX f b U
    exact ⟨q, nx, r2, hT, by omega⟩
  · intro k m U a _ _ hf ih roots p bank hp hs
    have hs' : ∀ s ∈ insert (neg a) U, Zo true bank (Zn f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · rw [Zaq]; exact ZaT rfl (hs a (Finset.mem_insert_self _ _))
      · exact hs s (Finset.mem_insert_of_mem hm)
    obtain ⟨q, nx, r2, hT, le2⟩ := ih hp hs'
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [ZcM f hu, Zaq, Zdx] at le2
    have m1 := ZaX f a U
    exact ⟨q, nx, r2, hT, by omega⟩
def ZaY (T Tp : Nat) : Bool := Nat.blt T (2 ^ 64) && (Nat.beq T Tp || Nat.beq T (Nat.xor Tp full))
lemma ZdS {x : Nat} : W (Nat.xor x full) = neg (W x) := by
  apply Zao; intro r; rw [Zai, ZG, ZG, ZaV]
  have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
  rw [hfr]; cases x.testBit r.val <;> rfl
lemma ZcX {T Tp : Nat} (h : ZaY T Tp = true) : W T = W Tp ∨ W T = neg (W Tp) := by
  simp only [ZaY, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with e | e
  · exact Or.inl (by rw [Nat.eq_of_beq_eq_true e])
  · exact Or.inr (by rw [Nat.eq_of_beq_eq_true e, ZdS])
lemma ZhK {T Tp : Nat} (h : ZaY T Tp = true) (f : Row → Row) {bank : List (ZA Row)}
    (ha : Zo true bank (Zn f (observe (W T)))) : Zo true bank (Zn f (observe (W Tp))) := by
  rcases ZcX h with e | e
  · rwa [← e]
  · rw [e, Zaq] at ha
    have := ZaT rfl ha; rwa [ZaQ] at this
lemma Zwm {T Tp : Nat} (h : ZaY T Tp = true) (f : Row → Row)
    (nc : ¬ZC (Zn f (observe (W Tp)))) : ¬ZC (Zn f (observe (W T))) := by
  rcases ZcX h with e | e
  · rwa [e]
  · rw [e, Zaq]; intro hc; exact nc (ZaQ (Zn f (observe (W Tp))) ▸ Zax hc)
def ZdA (k : Nat) (l : List Nat) (c : Zad) : Bool :=
  match ZaF true c.1 c.2.2.2 l 0 with
  | none => false
  | some s0 => Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s0)
lemma ZkZ (f : Row → Row) {l : List Nat} (nd : (l.map W).Nodup) :
    fmass f (l.map W).toFinset = mass (l.map (RF f)) := by
  classical
  unfold fmass mass
  rw [List.sum_toFinset _ nd, List.map_map, List.map_map]
  rfl
lemma Zpx {R : List Nat} {T Tp k : Nat} {l : List Nat} {c : Zad} (hc : Zco true R Tp c) (hr : ZaY T Tp = true)
    (nd : (l.map W).Nodup) (h : ZdA k l c = true) : ∀ n m, ¬ZJ (W T) n k m (l.map W).toFinset := by
  intro n m run
  obtain ⟨f, roots, bank, dom, nc, hreach, hP, lo⟩ := hc
  unfold ZdA at h
  cases hr0 : ZaF true c.1 c.2.2.2 l 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h
    simp only [Nat.blt_eq, Nat.add_eq] at h
    obtain ⟨h1, hs0⟩ := Zbt dom hP l 0 s0 hr0
    have hs : ∀ s ∈ (l.map W).toFinset, Zo true bank (Zn f (observe s)) := by
      intro s hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      exact h1 x hx
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract f (Zwm hr f nc) hreach hs
    have hb := lo q nx r2 (ZhK hr f hT)
    rw [ZkZ f nd] at le2
    have := ZkE dom l
    omega
def tbP (w r : Nat) : Bool := ZcH w (Nat.pow 2 r)
lemma ZoA (w r : Nat) : tbP w r = w.testBit r := ZaK w r
def ZiG (T m p q : Nat) (l : List Nat) : Bool :=
  Nat.blt p 64 && Nat.blt q 64 && tbP T p && !(tbP T q) &&
  l.all (fun e => bif Nat.beq m 0 then (!(tbP e p) || tbP e q) else (tbP e p == tbP e q))
lemma ZjO {T k m p q : Nat} {l : List Nat} (h : ZiG T m p q l = true) :
    ∀ n, ¬ZJ (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [ZiG, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', List.all_eq_true, ZoA] at h
  obtain ⟨⟨⟨⟨hp, hq⟩, tp⟩, tq⟩, hl⟩ := h
  let r : Row := ⟨p, hp⟩
  let s : Row := ⟨q, hq⟩
  have tr : bit r (W T) = true := (ZG r T).trans tp
  have ts : bit s (W T) = false := (ZG s T).trans tq
  cases hm : Nat.beq m 0
  · obtain ⟨v, hv, hne⟩ := run.diff r s (by rw [tr, ts]; exact Bool.noConfusion)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have c := hl x hx
    simp only [hm, Bool.cond_false, beq_iff_eq] at c
    exact hne (by rw [ZG, ZG]; exact c)
  · have lr : LeS (l.map W).toFinset r s := by
      intro e he hre
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      have c := hl x hx
      simp only [hm, Bool.cond_true, Bool.or_eq_true, Bool.not_eq_true'] at c
      rw [ZG] at hre ⊢
      rcases c with c | c
      · change x.testBit p = true at hre; rw [c] at hre; exact Bool.noConfusion hre
      · exact c
    have := (run.markov).1 (Nat.eq_of_beq_eq_true hm) r s lr tr
    rw [ts] at this; exact Bool.noConfusion this
def ZdT (T m c : Nat) (l : List Nat) : Bool :=
  let r1 := c % 64
  let r2 := c / 64 % 64
  let r3 := c / 4096 % 64
  let r4 := c / 262144 % 64
  Nat.ble m 1 && tbP T r1 && !(tbP T r2) && tbP T r3 && !(tbP T r4) &&
  l.all (fun e => (!(tbP e r1) || tbP e r2) && (!(tbP e r2) || tbP e r3) && (!(tbP e r3) || tbP e r4))
lemma ZhL {T k m c : Nat} {l : List Nat} (h : ZdT T m c l = true) :
    ∀ n, ¬ZJ (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [ZdT, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', List.all_eq_true, ZoA, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hm, t1⟩, t2⟩, t3⟩, t4⟩, hl⟩ := h
  have l64 : ∀ x, x % 64 < 64 := fun x => Nat.mod_lt _ (by omega)
  let r1 : Row := ⟨c % 64, l64 _⟩
  let r2 : Row := ⟨c / 64 % 64, l64 _⟩
  let r3 : Row := ⟨c / 4096 % 64, l64 _⟩
  let r4 : Row := ⟨c / 262144 % 64, l64 _⟩
  have le : ∀ (i j : Row), (∀ x ∈ l, x.testBit i.val = true → x.testBit j.val = true) → LeS (l.map W).toFinset i j := by
    intro i j hij e he hre
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    rw [ZG] at hre ⊢; exact hij x hx hre
  have imp : ∀ {a b : Bool}, (a = false ∨ b = true) → a = true → b = true := by
    intro a b h ha; rcases h with h | h
    · rw [ha] at h; exact Bool.noConfusion h
    · exact h
  exact (run.markov).2 hm r1 r2 r3 r4
    (le r1 r2 fun x hx => imp (hl x hx).1.1) (le r2 r3 fun x hx => imp (hl x hx).1.2) (le r3 r4 fun x hx => imp (hl x hx).2)
    ((ZG _ _).trans t1) ((ZG _ _).trans t2) ((ZG _ _).trans t3) ((ZG _ _).trans t4)
def Zbd (w : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => bif Nat.beq x w then xs else x :: Zbd w xs
def ZkI (s : List Nat) (k m a b : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  [0, 1].flatMap fun o =>
    let z := nb o a b
    bif Nat.beq z 0 || Nat.beq z full || ZR z s then [] else
    [true, false].flatMap fun ka => [true, false].map fun kb => (z :: kept ka a (kept kb b rest), k - 1, m)
def ZkJ (s : List Nat) (k m a : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  let z := Nat.xor a full
  bif ZR z s then [] else
  [true, false].map fun ka => (z :: kept ka a rest, k, m - 1)
def Zce (s : List Nat) (k m : Nat) : List (List Nat × Nat × Nat) :=
  (bif Nat.blt 0 k then s.flatMap (fun a => s.flatMap (fun b =>
      bif Nat.blt a b then ZkI s k m a b (Zbd b (Zbd a s)) else [])) else []) ++
  (bif Nat.blt 0 m then s.flatMap (fun a => ZkJ s k m a (Zbd a s)) else [])
abbrev Zj := List Nat × Nat × Nat
def Zcf (T : Nat) (cuts : List Zad) (D : List Zj) (CH : List Nat) (kid : List Nat) (k m h : Nat) : Bool :=
  bif Nat.blt h cuts.length then (match nth cuts h with | some c => ZdA k kid c | none => false) else
  let h1 := h - cuts.length
  bif Nat.blt h1 D.length then (match nth D h1 with
    | some e => Nat.ble k e.2.1 && Nat.ble m e.2.2 && Nat.beq e.1.length kid.length && kid.all (fun x => ZR x e.1)
    | none => false) else
  let h2 := h1 - D.length
  bif Nat.blt h2 4096 then ZiG T m (h2 / 64) (h2 % 64) kid else
  match nth CH (h2 - 4096) with
  | some c => ZdT T m c kid
  | none => false
def ZiH (T : Nat) (CP : List Nat) (kid : List Nat) (m : Nat) : Bool :=
  CP.any (fun c => bif Nat.blt c 4096 then ZiG T m (c / 64) (c % 64) kid else ZdT T m (c - 4096) kid)
def Zbm (T : Nat) (cuts : List Zad) (D : List Zj) (CH CP : List Nat) : List (List Nat × Nat × Nat) → List Nat → Option (List Nat)
  | [], hs => some hs
  | (kid, k, m) :: ks, hs =>
    bif Nat.blt (k + 1) kid.length || ZiH T CP kid m then Zbm T cuts D CH CP ks hs else
    match hs with
    | [] => none
    | h :: hs' => bif Zcf T cuts D CH kid k m h then Zbm T cuts D CH CP ks hs' else none
def ZiI (T : Nat) (cuts : List Zad) (D : List Zj) (CH CP : List Nat) (e : Zj) (hs : List Nat) : Option (List Nat) :=
  bif asc e.1 && !(ZR T e.1) then Zbm T cuts D CH CP (Zce e.1 e.2.1 e.2.2) hs else none
def ZdE (T : Nat) (cuts : List Zad) (D : List Zj) (CH CP : List Nat) : List Zj → List Nat → Bool
  | [], _ => true
  | e :: es, hs => match ZiI T cuts D CH CP e hs with
    | none => false
    | some hs' => ZdE T cuts D CH CP es hs'
def ZqU (WS : List (List Nat)) (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, c => bif Nat.beq c 0 then [] else ZdP WS (c % B - 1) :: ZqU WS B f (c / B)
def Zm (WS : List (List Nat)) (B t : Nat) (cs : List Nat) : List Zj :=
  cs.map (fun c => (ZqU WS B 16 (c / 4), t - c % 4, c % 4))
def unW (n : Nat) : Nat → List Nat
  | 0 => []
  | f + 1 => n % 18446744073709551616 :: unW (n / 18446744073709551616) f
def Zl (nc nD : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | p, h :: hs =>
    bif Nat.ble 1048576 h then (nc + (p + (h - 1048576) - 128)) :: Zl nc nD (p + (h - 1048576) - 128) hs
    else h :: Zl nc nD (bif Nat.ble nc h && Nat.blt h (nc + nD) then h - nc else p) hs
def ZqV (T : Nat) (e : Zj) : Prop := ∀ n, ¬ZJ (W T) n e.2.1 e.2.2 (e.1.map W).toFinset
def Zd (T : Nat) (D : List Zj) : Prop := ∀ e ∈ D, ZqV T e
lemma ZdU (T : Nat) : Zd T [] := fun _ h => by cases h
lemma Za {T D1 D2} (h1 : Zd T D1) (h2 : Zd T D2) : Zd T (D1 ++ D2) := by
  intro e he; rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact h2 e h
lemma ZbE {T cuts D CH CP} : ∀ (ks : List (List Nat × Nat × Nat)) (hs r : List Nat),
    Zbm T cuts D CH CP ks hs = some r → ∀ x ∈ ks, (Nat.blt (x.2.1 + 1) x.1.length || ZiH T CP x.1 x.2.2) = true ∨
      ∃ h, Zcf T cuts D CH x.1 x.2.1 x.2.2 h = true
  | [], _, _, _ => fun _ hx => by cases hx
  | (kid, k, m) :: ks, hs, r, hc => by
    intro x hx
    unfold Zbm at hc
    cases he : (Nat.blt (k + 1) kid.length || ZiH T CP kid m)
    · rw [he] at hc; simp only [Bool.cond_false] at hc
      cases hs with
      | nil => cases hc
      | cons h hs' =>
        simp only at hc
        cases hh : Zcf T cuts D CH kid k m h
        · rw [hh] at hc; cases hc
        · rw [hh] at hc; simp only [Bool.cond_true] at hc
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inr ⟨h, hh⟩
          · exact ZbE ks hs' r hc x hx
    · rw [he] at hc; simp only [Bool.cond_true] at hc
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl he
      · exact ZbE ks hs r hc x hx
lemma Zpy {R : List Nat} {Tp T : Nat} {cuts : List Zad} {D : List Zj} {CH CP : List Nat}
    (hraw : ZaY T Tp = true) (hcuts : ∀ x ∈ cuts, Zco true R Tp x) (hD : Zd T D)
    {kid : List Nat} {k m : Nat} (nd : (kid.map W).Nodup)
    (h : (Nat.blt (k + 1) kid.length || ZiH T CP kid m) = true ∨ ∃ h, Zcf T cuts D CH kid k m h = true) :
    ∀ n, ¬ZJ (W T) n k m (kid.map W).toFinset := by
  intro n run
  rcases h with h | ⟨hh, h⟩
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · have := run.size
      rw [List.toFinset_card_of_nodup nd, List.length_map] at this
      simp only [Nat.blt_eq] at h; omega
    · obtain ⟨c, _, hc⟩ := List.any_eq_true.mp h
      cases hb : Nat.blt c 4096
      · rw [hb] at hc; exact ZhL hc n run
      · rw [hb] at hc; exact ZjO hc n run
  unfold Zcf at h
  cases hb : Nat.blt hh cuts.length
  · rw [hb] at h; simp only [Bool.cond_false] at h
    cases hb1 : Nat.blt (hh - cuts.length) D.length
    · rw [hb1] at h; simp only [Bool.cond_false] at h
      cases hb2 : Nat.blt (hh - cuts.length - D.length) 4096
      · rw [hb2] at h; simp only [Bool.cond_false] at h
        cases hn : nth CH (hh - cuts.length - D.length - 4096) with
        | none => rw [hn] at h; exact Bool.noConfusion h
        | some c => rw [hn] at h; exact ZhL h n run
      · rw [hb2] at h; simp only [Bool.cond_true] at h
        exact ZjO h n run
    · rw [hb1] at h; simp only [Bool.cond_true] at h
      cases hn : nth D (hh - cuts.length) with
      | none => rw [hn] at h; exact Bool.noConfusion h
      | some e =>
        rw [hn] at h
        simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨hk, hm⟩, hl⟩, hsub⟩ := h
        have de := hD e (ZbA hn)
        have sub : (kid.map W).toFinset ⊆ (e.1.map W).toFinset := by
          intro v hv
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          have := hsub x hx
          simp only [ZR, List.any_eq_true] at this
          obtain ⟨y', hy', e'⟩ := this
          rw [← Nat.eq_of_beq_eq_true e']
          exact List.mem_toFinset.mpr (List.mem_map_of_mem hy')
        have eq : (kid.map W).toFinset = (e.1.map W).toFinset := by
          apply Finset.eq_of_subset_of_card_le sub
          rw [List.toFinset_card_of_nodup nd, List.length_map, ← Nat.eq_of_beq_eq_true hl]
          exact (List.toFinset_card_le _).trans (by rw [List.length_map])
        exact de n (eq ▸ run.mono hk hm)
  · rw [hb] at h; simp only [Bool.cond_true] at h
    cases hn : nth cuts hh with
    | none => rw [hn] at h; exact Bool.noConfusion h
    | some c =>
      rw [hn] at h
      exact Zpx (hcuts c (ZbA hn)) hraw nd h n m run
lemma Zcr {w : Nat} (hw : w < 2 ^ 64) : ∀ (l : List Nat), (∀ x ∈ l, x < 2 ^ 64) →
    (Zbd w l).map W = (l.map W).erase (W w)
  | [], _ => rfl
  | x :: xs, h => by
    have ih := Zcr hw xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases e : x = w
    · subst e; simp only [Zbd, Nat.beq_refl, Bool.cond_true, List.map_cons, List.erase_cons_head]
    · have ne : W x ≠ W w := fun h' => e (ZcV (h x (List.mem_cons_self ..)) hw h')
      simp only [Zbd, nbeq e, Bool.cond_false, List.map_cons]
      rw [List.erase_cons_tail (by simpa only [beq_iff_eq] using ne), ih]
lemma ZjP (w : Nat) : ∀ (l : List Nat), ∀ x ∈ Zbd w l, x ∈ l
  | [], _, h => by cases h
  | y :: ys, x, h => by
    unfold Zbd at h
    cases hb : Nat.beq y w
    · rw [hb] at h; simp only [Bool.cond_false] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ZjP w ys x h)
    · rw [hb] at h; simp only [Bool.cond_true] at h
      exact List.mem_cons_of_mem _ h
lemma ZoB {d : Nat} (hd : d < 2) (a b : Sig) : bin d a b = bin d b a := by
  have : d = 0 ∨ d = 1 := by omega
  rcases this with rfl | rfl
  · simp only [bin, ite_true, BitVec.and_comm]
  · simp only [bin, Nat.reduceEqDiff, ite_false, ite_true, BitVec.or_comm]
lemma ZkK {z : Nat} {s : List Nat} (h : z ∈ s) : ZR z s = true :=
  List.any_eq_true.mpr ⟨z, h, Nat.beq_refl z⟩
lemma Zpz (X : Sig) (U : Finset Sig) :
    (if decide (X ∈ U) then insert X (U.erase X) else U.erase X) = U := by
  by_cases h : X ∈ U
  · simp only [decide_eq_true h, ite_true, Finset.insert_erase h]
  · simp only [decide_eq_false h, Bool.false_eq_true, ite_false, Finset.erase_eq_of_notMem h]
lemma ZjQ {z : Nat} {s : List Nat} (h : W z ∉ (s.map W).toFinset) : ZR z s = false := by
  cases hm1 : ZR z s
  · rfl
  · obtain ⟨w, hw, ew⟩ := List.any_eq_true.mp hm1
    exact absurd (List.mem_toFinset.mpr (List.mem_map_of_mem hw)) (by rw [Nat.eq_of_beq_eq_true ew]; exact h)
lemma Zla {R : List Nat} {Tp T : Nat} {cuts : List Zad} {D : List Zj} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaY T Tp = true) (hcuts : ∀ x ∈ cuts, Zco true R Tp x) (hD : Zd T D)
    {e : Zj} {hs r : List Nat} (h : ZiI T cuts D CH CP e hs = some r) : ZqV T e := by
  classical
  obtain ⟨s, k, m⟩ := e
  unfold ZiI at h
  cases hst : (asc s && !(ZR T s))
  · rw [hst] at h; cases h
  rw [hst] at h; simp only [Bool.cond_true] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hst
  obtain ⟨hasc, hTs⟩ := hst
  obtain ⟨snd, swnd⟩ := ZhG hasc
  have s64 := (ZjA hasc).2
  have allk := ZbE _ hs r h
  have memS : ∀ {A : Sig}, A ∈ (s.map W).toFinset → ∃ a ∈ s, W a = A := by
    intro A hA; exact List.mem_map.mp (List.mem_toFinset.mp hA)
  have kill : ∀ x ∈ Zce s k m, (x.1.map W).Nodup → ∀ n, ¬ZJ (W T) n x.2.1 x.2.2 (x.1.map W).toFinset :=
    fun x hx nd => Zpy hraw hcuts hD nd (allk x hx)
  have s64' : ∀ x ∈ s, x < 2 ^ 64 := s64
  intro n run
  cases n with
  | zero =>
    obtain ⟨eq, _⟩ := run
    have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [ZcV (s64 a ha) hT ea] at ha
    rw [ZkK ha] at hTs; exact Bool.noConfusion hTs
  | succ n =>
  rcases run with ⟨eq, _⟩ | ⟨U, A, B, d, hd, hk, hS, hA, hB, hAB, hf, tail⟩ | ⟨U, A, hm, hS, hA, hf, tail⟩
  · have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [ZcV (s64 a ha) hT ea] at ha
    rw [ZkK ha] at hTs; exact Bool.noConfusion hTs
  · obtain ⟨a, ha, rfl⟩ := memS (hS ▸ Finset.mem_insert_self _ _)
    obtain ⟨b, hb, rfl⟩ := memS (hS ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hab : a ≠ b := fun e => hAB (by rw [e])
    have zp := tail.proper_mem _ (Finset.mem_insert_self _ _)
    have key : ∀ x y : Nat, x ∈ s → y ∈ s → x < y → (W x = W a ∧ W y = W b ∨ W x = W b ∧ W y = W a) → False := by
      intro x y hx hy hxy hcase
      have Seq : (s.map W).toFinset = insert (W x) (insert (W y) U) := by
        rcases hcase with ⟨ex, ey⟩ | ⟨ex, ey⟩
        · rw [ex, ey]; exact hS
        · rw [ex, ey, hS, Finset.insert_comm]
      have Zeq : bin d (W a) (W b) = W (nb d x y) := by
        rw [Zgw]; rcases hcase with ⟨ex, ey⟩ | ⟨ex, ey⟩
        · rw [ex, ey]
        · rw [ex, ey, ZoB hd]
      have hf' : W (nb d x y) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
      let rest := Zbd y (Zbd x s)
      let ka := decide (W x ∈ U)
      let kb := decide (W y ∈ U)
      let kid : List Nat × Nat × Nat := (nb d x y :: kept ka x (kept kb y rest), k - 1, m)
      have rest_map : rest.map W = ((s.map W).erase (W x)).erase (W y) := by
        have h1 := Zcr (s64 x hx) s s64'
        have h2 := Zcr (s64 y hy) (Zbd x s) (fun t ht => s64 t (ZjP _ _ t ht))
        rw [h1] at h2; exact h2
      have kmem : kid ∈ Zce s k m := by
        unfold Zce
        apply List.mem_append_left
        rw [Nat.blt_eq.mpr hk]; simp only [Bool.cond_true]
        refine List.mem_flatMap.mpr ⟨x, hx, List.mem_flatMap.mpr ⟨y, hy, ?_⟩⟩
        rw [Nat.blt_eq.mpr hxy]; simp only [Bool.cond_true]
        unfold ZkI
        refine List.mem_flatMap.mpr ⟨d, by have : d = 0 ∨ d = 1 := by omega
                                           rcases this with rfl | rfl <;> simp, ?_⟩
        have c1 : (Nat.beq (nb d x y) 0 || Nat.beq (nb d x y) full || ZR (nb d x y) s) = false := by
          simp only [Bool.or_eq_false_iff]
          exact ⟨⟨nbeq fun e => zp.1 (by rw [Zeq, e]; rfl), nbeq fun e => zp.2 (by rw [Zeq, e, Zol])⟩, ZjQ hf'⟩
        dsimp only; rw [c1]; simp only [Bool.cond_false]
        exact List.mem_flatMap.mpr ⟨ka, by cases ka <;> simp, List.mem_map.mpr ⟨kb, by cases kb <;> simp, rfl⟩⟩
      have kmap : kid.1.map W = W (nb d x y) :: kept ka (W x) (kept kb (W y) (((s.map W).erase (W x)).erase (W y))) := by
        simp only [kid, List.map_cons, Zck, ← rest_map]
      have restS : (((s.map W).erase (W x)).erase (W y)).toFinset = (U.erase (W x)).erase (W y) := by
        rw [Zbl (swnd.erase _), Zbl swnd, Seq]
        ext j; simp only [Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
               fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
      have hxy' : W x ≠ W y := fun e => (Nat.ne_of_lt hxy) (ZcV (s64 x hx) (s64 y hy) e)
      have kfin : (kid.1.map W).toFinset = insert (bin d (W a) (W b)) U := by
        rw [kmap, List.toFinset_cons, ZaR, ZaR, restS, Zeq]
        congr 1
        exact ZaJ (W x) (W y) U
      have rnd : (((s.map W).erase (W x)).erase (W y)).Nodup := (swnd.erase _).erase _
      have xr : W x ∉ ((s.map W).erase (W x)).erase (W y) := fun h => swnd.not_mem_erase (List.mem_of_mem_erase h)
      have yr : W y ∉ ((s.map W).erase (W x)).erase (W y) := (swnd.erase _).not_mem_erase
      have nd : (kid.1.map W).Nodup := by
        rw [kmap]
        refine List.nodup_cons.mpr ⟨?_, ZaE ka _ _ (ZaE kb _ _ rnd yr) ?_⟩
        · intro hz
          apply hf'
          apply List.mem_toFinset.mpr
          rcases Zay hz with e | hz
          · rw [e]; exact List.mem_map_of_mem hx
          rcases Zay hz with e | hz
          · rw [e]; exact List.mem_map_of_mem hy
          · exact List.mem_of_mem_erase (List.mem_of_mem_erase hz)
        · intro hz; rcases Zay hz with e | hz
          · exact hxy' e
          · exact xr hz
      exact kill kid kmem nd n (kfin ▸ tail)
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · exact key a b ha hb hlt (Or.inl ⟨rfl, rfl⟩)
    · exact key b a hb ha hlt (Or.inr ⟨rfl, rfl⟩)
  · obtain ⟨a, ha, rfl⟩ := memS (hS ▸ Finset.mem_insert_self _ _)
    have Zeq : neg (W a) = W (Nat.xor a full) := ZdS.symm
    have hf' : W (Nat.xor a full) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
    let rest := Zbd a s
    let ka := decide (W a ∈ U)
    let kid : List Nat × Nat × Nat := (Nat.xor a full :: kept ka a rest, k, m - 1)
    have rest_map : rest.map W = (s.map W).erase (W a) := Zcr (s64 a ha) s s64'
    have kmem : kid ∈ Zce s k m := by
      unfold Zce
      apply List.mem_append_right
      rw [Nat.blt_eq.mpr hm]; simp only [Bool.cond_true]
      refine List.mem_flatMap.mpr ⟨a, ha, ?_⟩
      unfold ZkJ
      dsimp only; rw [ZjQ hf']; simp only [Bool.cond_false]
      exact List.mem_map.mpr ⟨ka, by cases ka <;> simp, rfl⟩
    have kmap : kid.1.map W = W (Nat.xor a full) :: kept ka (W a) ((s.map W).erase (W a)) := by
      simp only [kid, List.map_cons, Zck, ← rest_map]
    have kfin : (kid.1.map W).toFinset = insert (neg (W a)) U := by
      rw [kmap, List.toFinset_cons, ZaR, Zbl swnd, hS, Zeq]
      congr 1
      rw [Finset.erase_insert_eq_erase]
      exact Zpz (W a) U
    have nd : (kid.1.map W).Nodup := by
      rw [kmap]
      refine List.nodup_cons.mpr ⟨?_, ZaE ka _ _ (swnd.erase _) swnd.not_mem_erase⟩
      intro hz
      apply hf'
      apply List.mem_toFinset.mpr
      rcases Zay hz with e | hz
      · rw [e]; exact List.mem_map_of_mem ha
      · exact List.mem_of_mem_erase hz
    exact kill kid kmem nd n (kfin ▸ tail)
lemma ZjR {R : List Nat} {Tp T : Nat} {cuts : List Zad} {D : List Zj} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaY T Tp = true) (hcuts : ∀ x ∈ cuts, Zco true R Tp x) (hD : Zd T D) :
    ∀ (D' : List Zj) (hs : List Nat), ZdE T cuts D CH CP D' hs = true → Zd T D'
  | [], _, _ => ZdU T
  | e :: es, hs, h => by
    unfold ZdE at h
    cases hst : ZiI T cuts D CH CP e hs with
    | none => rw [hst] at h; exact Bool.noConfusion h
    | some hs' =>
      rw [hst] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Zla hT hraw hcuts hD hst
      · exact ZjR hT hraw hcuts hD es hs' h x hx
lemma Zdw {l : List Sig} {i : Nat} {x : Sig} (h : l.getD i zero = x) (hx : x ≠ zero) : x ∈ l := by
  rw [List.getD_eq_getElem?_getD] at h
  cases e : l[i]? with
  | none => rw [e] at h; exact absurd h.symm hx
  | some y => rw [e] at h; simp only [Option.getD_some] at h; rw [← h]; exact List.mem_of_getElem? e
lemma Zlb (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper (gv w g)) (hn : gv w g ∉ w) :
    (ZM g = false ∧ ∃ d a b, d < 2 ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ gv w g = bin d a b) ∨
    (ZM g = true ∧ ∃ a ∈ w, proper a ∧ gv w g = neg a) := by
  cases hg : ZM g
  · left
    refine ⟨rfl, ?_⟩
    have e : w.map (nrm false) = w := by
      conv_rhs => rw [← List.map_id w]
      exact List.map_congr_left (fun a _ => ZbF a)
    have r := Zps false w g h (fun _ => hg)
    rw [e] at r
    rcases r with r | ⟨_, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
    · unfold ZaI represented at r; rw [ZbF] at r
      exact absurd hp (r.resolve_left hn)
    · rw [ZbF] at eq
      exact ⟨d, a, b, by rcases hd with hd | ⟨hd, _⟩; exact hd; exact Bool.noConfusion hd, ha, hb, pa, pb, hab, eq⟩
  · right
    refine ⟨rfl, ?_⟩
    obtain ⟨o, l⟩ := g
    have ho : o = GateOp.not := by cases o <;> simp only [ZM] at hg <;> first | rfl | exact Bool.noConfusion hg
    subst ho
    cases l with
    | nil => exact absurd hp (by simp only [gv, List.map_nil, List.headD_nil]; exact fun h => h.2 (by decide))
    | cons i l =>
      have hv : gv w ⟨GateOp.not, i :: l⟩ = neg (w.getD i zero) := rfl
      rw [hv] at hp ⊢
      have pa := Zcj hp
      exact ⟨w.getD i zero, Zdw rfl pa.1, pa, rfl⟩
lemma ZpA {T : Sig} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper T) (hout : T ∈ execute gs w) :
    ∃ n S, ZJ T n (gs.countP (fun g => !ZM g)) (gs.countP ZM) S ∧ ∀ a ∈ S, a ∈ w := by
  classical
  induction gs generalizing w with
  | nil => exact ⟨0, {T}, ZJ.stop' 0 _ _ hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨n, S, run, sub⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha)) hout
    have c1 : (g :: gs).countP (fun g => !ZM g) = gs.countP (fun g => !ZM g) + (if ZM g then 0 else 1) := by
      rw [List.countP_cons]; try (cases ZM g <;> simp)
    have c2 : (g :: gs).countP ZM = gs.countP ZM + (if ZM g then 1 else 0) := by
      rw [List.countP_cons]; try (cases ZM g <;> simp)
    rw [c1, c2]
    set z := gv w g
    by_cases hz : z ∈ S ∧ z ∉ w
    · obtain ⟨hzS, hzw⟩ := hz
      have zp := run.proper_mem z hzS
      have hU : ∀ a ∈ S.erase z, a ∈ w := by
        intro a ha
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp ha
        exact (List.mem_append.mp (sub a hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
      have hSz : insert z (S.erase z) = S := Finset.insert_erase hzS
      rcases Zlb w g (legal g (List.mem_cons_self ..)) zp hzw with ⟨hg, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩ | ⟨hg, a, ha, pa, eq⟩
      · rw [hg]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        refine ⟨n + 1, insert a (insert b (S.erase z)), ?_, ?_⟩
        · apply ZJ.two' hd pa pb hab
          · intro hm; rw [← eq] at hm
            rcases Finset.mem_insert.mp hm with e | hm
            · exact hzw (by rw [show z = gv w g from rfl, e]; exact ha)
            rcases Finset.mem_insert.mp hm with e | hm
            · exact hzw (by rw [show z = gv w g from rfl, e]; exact hb)
            · exact (Finset.notMem_erase z S) hm
          · rw [← eq, hSz]; exact run
        · intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact ha
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact hb
          · exact hU v hv
      · rw [hg]; simp only [ite_true, Nat.add_zero]
        refine ⟨n + 1, insert a (S.erase z), ?_, ?_⟩
        · apply ZJ.one' pa
          · intro hm; rw [← eq] at hm
            rcases Finset.mem_insert.mp hm with e | hm
            · exact hzw (by rw [show z = gv w g from rfl, e]; exact ha)
            · exact (Finset.notMem_erase z S) hm
          · rw [← eq, hSz]; exact run
        · intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact ha
          · exact hU v hv
    · refine ⟨n, S, run.mono (by split <;> omega) (by split <;> omega), ?_⟩
      intro a ha
      rcases List.mem_append.mp (sub a ha) with h | h
      · exact h
      · have := List.mem_singleton.mp h; subst this
        by_contra hw; exact hz ⟨ha, hw⟩
lemma Zky {T p0 p1 p2 p3 : Nat} (hnm : ZkY T p0 p1 p2 p3 = true) (C : Circuit)
    (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) : 2 ≤ C.gates.countP ZM := by
  classical
  simp only [ZkY, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  have twoNots : 2 ≤ C.gates.countP ZM := by
    by_contra hlt2
    have hle1 : C.gates.countP ZM ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := Zox ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP ZM) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, ZM g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        ZaG C.gates (Zbc C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (ZbK p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP ZM = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := ZdQ C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [ZM, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        ZaG pre (Zbc pre lgpre hpre) (x p0) (x p1) rfl (ZbK p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        ZaG pre (Zbc pre lgpre hpre) (x p1) (x p2) rfl (ZbK p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        ZaG pre (Zbc pre lgpre hpre) (x p2) (x p3) rfl (ZbK p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [ZbJ, ZbJ]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [ZbJ, ZbJ]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := Zbq g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := Zbq g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := ZdR l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply ZaG post (Zbc post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := Zbq g hgop hpre01 hv1
        have hstep01 := ZdR l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply ZaG post (Zbc post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  exact twoNots
lemma ZdF {T Tp V Lf p0 p1 p2 p3 : Nat} {E}
    (hraw : ZaY T Tp = true) (hnm : ZkY T p0 p1 p2 p3 = true)
    (hB : Zv Tp [0, 1, 2, 3, 4, 5] E = true) (hf : ZN true [0, 1, 2, 3, 4, 5] Tp Lf) (hV : V ≤ Lf + 3)
    (hroot : Zd T [([0, 1, 2, 3, 4, 5].map xN, V - 3, 2)])
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have two := Zky hnm C legal correct
  have hsum := ZjN C.gates
  have b := ZbG hB
  have hT64 : T < 2 ^ 64 := by simp only [ZaY, Bool.and_eq_true, Nat.blt_eq] at hraw; exact hraw.1
  have pT : proper (W T) := by
    rcases ZcX hraw with e | e
    · rw [e]; exact b.2.2.2.2.2
    · rw [e]; apply Zcj; rw [Zjw]; exact b.2.2.2.2.2
  have goalEq : (execute C.gates ZW).getD C.output zero = W T := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (ZkH C legal C.output r).trans ((correct (sample r)).trans (ZjL T r).symm)
  obtain ⟨n, S, run, sub⟩ := ZpA C.gates ZW legal pT (Zdw goalEq pT.1)
  have eqS : S = ZW.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha)
      have hd' : bit r (W T) ≠ bit s (W T) := by
        rcases ZcX hraw with e | e
        · rwa [e]
        · rw [e, Zai, Zai]; intro h'; exact hd (by simpa only [Bool.not_inj_iff] using h')
      obtain ⟨v, hv, hne⟩ := run.diff r s hd'
      by_cases veq : v = a
      · exact veq ▸ hv
      · exact absurd (iso v (sub v hv) veq) hne
  rw [eqS] at run
  by_cases m3 : 3 ≤ C.gates.countP ZM
  · have nc : ¬ZC (Zn id (observe (W T))) := Zba pT
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract id nc (ZI.start (u := true) (roots := ZW.map observe))
      (fun s hs => Or.inl (List.mem_map_of_mem (List.mem_toFinset.mp hs)))
    have := hf q nx r2 (ZhK hraw id hT)
    omega
  · have m2 : C.gates.countP ZM = 2 := by omega
    rw [m2] at run
    have run' := run.mono (k' := V - 3) (m' := 2) (by omega) (Nat.le_refl _)
    have e : (([0, 1, 2, 3, 4, 5].map xN).map W).toFinset = ZW.toFinset := by
      simp only [ZW, Zaf, List.map_map]; rfl
    exact hroot _ (List.mem_singleton_self _) n (by rw [e]; exact run')
def w0 : Nat := 0xffff0000ffff0000
def w1 : Nat := 0xaaaaaaaaaaaaaaaa
def w2 : Nat := 0xcccccccccccccccc
def w3 : Nat := 0xffffffff00000000
def w4 : Nat := 0xf0f0f0f0f0f0f0f0
def w5 : Nat := 0xff00ff00ff00ff00
def w6 : Nat := 0xaa00aa00aa00aa00
def w7 : Nat := 0xffffaaaaffffaaaa
def w8 : Nat := 0xcccccccc00000000
def w9 : Nat := 0xffffffff
def w10 : Nat := 0xffff000000000000
def w11 : Nat := 0xffffffffffff
def w12 : Nat := 0xf0f0f0f000000000
def w13 : Nat := 0xf0f00000f0f00000
def w14 : Nat := 0x55ff55ff55ff55ff
def w15 : Nat := 0xaaaa0000aaaa0000
def w16 : Nat := 0xff00aa00ff00aa00
def w17 : Nat := 0xaaaaaaaaaaaa
def w18 : Nat := 0xf0f0000000000000
def w19 : Nat := 0xffffaaaaaaaaaaaa
def w20 : Nat := 0xffffaaaa00000000
def w21 : Nat := 0xff000000ff0000
def w22 : Nat := 0xcccc0000cccc0000
def w23 : Nat := 0xeeeeeeeeaaaaaaaa
def w24 : Nat := 0xffffccccffffcccc
def w25 : Nat := 0xffff0000ffffffff
def w26 : Nat := 0xaaaaaaaa00000000
def w27 : Nat := 0x8888888888888888
def w28 : Nat := 0x5555ffffffff
def w29 : Nat := 0xffffaa00ffffaa00
def w30 : Nat := 0xccccccccffffffff
def w31 : Nat := 0x55555555ffffffff
def w32 : Nat := 0xff000000ff000000
def w33 : Nat := 0xeeeeeeeeeeeeeeee
def w34 : Nat := 0xffffccccffff0000
def w35 : Nat := 0xaa000000aa000000
def w36 : Nat := 0xffffcccc00000000
def w37 : Nat := 0xf0f0ffff00000000
def w38 : Nat := 0xaaaaffffaaaa
def w39 : Nat := 0xaa00aa0000000000
def w40 : Nat := 0xf0f0a0a0f0f0a0a0
def w41 : Nat := 0xf0f00000ffffffff
def w42 : Nat := 0xffffff00ffffff00
def w43 : Nat := 0xf0f0ffffffffffff
def w44 : Nat := 0xa0a0a0a0a0a0a0a0
def w45 : Nat := 0xeeeeeeee00000000
def w46 : Nat := 0xffccffccffccffcc
def w47 : Nat := 0xffff00000000
def w48 : Nat := 0xff00aa00aa00aa00
def w49 : Nat := 0xffffaaaaffff0000
def w50 : Nat := 0xf0f0f0f0ffffffff
def w51 : Nat := 0x8800880088008800
def w52 : Nat := 0xee00ee00aa00aa00
def w53 : Nat := 0x3300330033003300
def w54 : Nat := 0xaaaa0000aaaa
def w55 : Nat := 0xffffffffaa00aa00
def w56 : Nat := 0x5f5f00005f5f0000
def w57 : Nat := 0x11111111ffffffff
def w58 : Nat := 0xaa00aaaaaa00aaaa
def w59 : Nat := 0xeecceecceecceecc
def w60 : Nat := 0xaaaa000000000000
def w61 : Nat := 0xeeeeaaaaeeeeaaaa
def w62 : Nat := 0xffff8888ffff8888
def w63 : Nat := 0x3333ffffffff
def w64 : Nat := 0xffffaa00aa00aa00
def w65 : Nat := 0xf0f0a0a000000000
def w66 : Nat := 0xffffffffffff0000
def w67 : Nat := 0xee00ee00ee00ee00
def w68 : Nat := 0xcccc0000ffffffff
def w69 : Nat := 0xffffaa0000000000
def w70 : Nat := 0xf0f00000f0f0000
def w71 : Nat := 0xff000000ff00
def w72 : Nat := 0x55ff55ff55ff
def w73 : Nat := 0xccffccccccffcccc
def w74 : Nat := 0xcccc000000000000
def w75 : Nat := 0x55ff55ffffffffff
def w76 : Nat := 0xffffeeeeffffaaaa
def w77 : Nat := 0xc0c0c0c0c0c0c0c0
def w78 : Nat := 0x55ffffff55ffffff
def w79 : Nat := 0x55ffffffffff
def w80 : Nat := 0x55ff00aa55ff00aa
def w81 : Nat := 0xaa00aa00aa00aa
def w82 : Nat := 0xeeee0000eeee0000
def w83 : Nat := 0x5555ffffffffffff
def w84 : Nat := 0xaa00000000000000
def w85 : Nat := 0xf0f0aaaaffffaaaa
def w86 : Nat := 0xaa000000aa0000
def w87 : Nat := 0xcccc8888cccc8888
def w88 : Nat := 0x2222222222222222
def w89 : Nat := 0xaaaa8888aaaa8888
def w90 : Nat := 0xffff0000cccc0000
def w91 : Nat := 0xffff3333ffff
def w92 : Nat := 0xa0a0aaaaa0a0aaaa
def w93 : Nat := 0xcc00cccccc00cccc
def w94 : Nat := 0xaaaaaa00aaaaaa00
def w95 : Nat := 0xffffcccccccccccc
def w96 : Nat := 0xffff55ffffff
def w97 : Nat := 0xffaaff00ffaaff00
def w98 : Nat := 0xff000000ff00ff00
def w99 : Nat := 0xffff0000aa000000
def w100 : Nat := 0xf0f0c0c000000000
def w101 : Nat := 0xffffeeeeaaaaaaaa
def w102 : Nat := 0xcccceeeeeeeeeeee
def w103 : Nat := 0x55ffaaaa55ffaaaa
def w104 : Nat := 0xcccccccccccc0000
def w105 : Nat := 0x3030303030303030
def w106 : Nat := 0xccccffccccccffcc
def w107 : Nat := 0xff00ffaaff00ffaa
def w108 : Nat := 0x55ff000055ff0000
def w109 : Nat := 0xffffffffaaaaaaaa
def w110 : Nat := 0x55ff55ff
def w111 : Nat := 0x88888888aaaaaaaa
def w112 : Nat := 0xaaaa0000aaaaaaaa
def w113 : Nat := 0xcc00cc00ff00ff00
def w114 : Nat := 0xeeeeccccaaaa0000
def w115 : Nat := 0xee00aa00ee00aa00
def w116 : Nat := 0xffffeeeeffff0000
def w117 : Nat := 0x88008800aa00aa00
def w118 : Nat := 0xaa000000aa00aa00
def w119 : Nat := 0xaa00aa00aa00
def w120 : Nat := 0xa0a0a0a0a0a0a0a
def w121 : Nat := 0xaa88aa88aa88aa88
def w122 : Nat := 0x3333000033330000
def w123 : Nat := 0xc0f0c0f0c0f0c0f0
def w124 : Nat := 0xffc0ffc0ffc0ffc0
def w125 : Nat := 0xeecceecc00000000
def w126 : Nat := 0xf0f0a000f0f0a000
def w127 : Nat := 0xddffddff55ff55ff
def w128 : Nat := 0xffcc0000ffcc0000
def w129 : Nat := 0xa0a00000a0a0000
def w130 : Nat := 0xccff0000ccff0000
def w131 : Nat := 0xcccccccccccc
def w132 : Nat := 0xeecceeccaa00aa00
def w133 : Nat := 0xeeee0000aaaa0000
def w134 : Nat := 0xeeeeaaaaaaaaaaaa
def w135 : Nat := 0xf0f0a0a0a0a0a0a0
def w136 : Nat := 0x1133113355ff55ff
def w137 : Nat := 0x2a2a2a2a2a2a2a2a
def w138 : Nat := 0xffff3300ffff3300
def w139 : Nat := 0xcc00cc00cc00cc
def w140 : Nat := 0xf000f000f000f0
def w141 : Nat := 0xaaaaaaaa
def w142 : Nat := 0xcccc0000ffff0000
def w143 : Nat := 0xaaaaffffffffffff
def w144 : Nat := 0x55550000ffff0000
def w145 : Nat := 0xffff8800ffff8800
def w146 : Nat := 0xffffaa00ffff0000
def w147 : Nat := 0xcc000000ff00ff00
def w148 : Nat := 0xf0f0f5f5ffffffff
def w149 : Nat := 0x8888aaaaaaaaaaaa
def w150 : Nat := 0x8888cccccccccccc
def w151 : Nat := 0xaa00ffffffffffff
def w152 : Nat := 0x55ffffffffffffff
def w153 : Nat := 0xffff55ff55ff55ff
def w154 : Nat := 0xf8f0f8f088008800
def w155 : Nat := 0xfafafafafafafafa
def w156 : Nat := 0xffcc0000ffcc
def w157 : Nat := 0xcc00cc00cc00cc00
def w158 : Nat := 0xffffffffcccccccc
def w159 : Nat := 0xcccccccc88888888
def w160 : Nat := 0xccccffffffffffff
def w161 : Nat := 0x11ff11ff11ff11ff
def w162 : Nat := 0xcccccccc88008800
def w163 : Nat := 0xeecc0000eecc0000
def w164 : Nat := 0xffffaaaaeeeeaaaa
def w165 : Nat := 0xf0f0fafafafafafa
def w166 : Nat := 0xeeeeeeeeeeee
def w167 : Nat := 0x1133ffff1133ffff
def w168 : Nat := 0xf0f0a00000000000
def w169 : Nat := 0xf8f08800f8f08800
def w170 : Nat := 0xf0f0aaaaaaaaaaaa
def w171 : Nat := 0xcccceeee00000000
def w172 : Nat := 0xeeeeaaaaaaaa
def w173 : Nat := 0x8800cccccccccccc
def w174 : Nat := 0xf8f0000088000000
def w175 : Nat := 0x70fffff77ffffff
def w176 : Nat := 0xfcfcfcfcfcfcfcfc
def w177 : Nat := 0xc0c0c0c0c0c0c0c
def w178 : Nat := 0x5050505050505050
def w179 : Nat := 0xffff0000ffff00
def w180 : Nat := 0x22aa222222aa2222
def w181 : Nat := 0x22ff222222ff2222
def w182 : Nat := 0x88aa888888aa8888
def w183 : Nat := 0xf0f0fafaf0f0fafa
def w184 : Nat := 0x5500ff005500ff00
def w185 : Nat := 0xf0f0f000f0f0f00
def w186 : Nat := 0xf000f000f000f000
def w187 : Nat := 0xffccccccffcccccc
def w188 : Nat := 0xaaaaaaaaffffffff
def w189 : Nat := 0xffff0000aaaa0000
def w190 : Nat := 0xffffaaaa
def w191 : Nat := 0xaa00aa00ff00ff00
def w192 : Nat := 0xaaaa0000ffffffff
def w193 : Nat := 0x55ff55ff00000000
def w194 : Nat := 0xeeccaa00eeccaa00
def w195 : Nat := 0xf0f0a0a0f0f00000
def w196 : Nat := 0xffff888800000000
def w197 : Nat := 0xffff8888ffffaaaa
def w198 : Nat := 0x7777ffffffff
def w199 : Nat := 0x11331133ffffffff
def w200 : Nat := 0x113355ff113355ff
def w201 : Nat := 0x11ff11ff55ff55ff
def w202 : Nat := 0xee00aa00aa00aa00
def w203 : Nat := 0x8800aa00aa00aa00
def w204 : Nat := 0xaa00ffffaa00aa00
def w205 : Nat := 0x70f070f77ff77ff
def w206 : Nat := 0x5555aaaaffffaaaa
def w207 : Nat := 0xb0b0b0b0b0b0b0b0
def w208 : Nat := 0xd0d0d0d0d0d0d0d0
def w209 : Nat := 0xf2f2f2f2f2f2f2f2
def w210 : Nat := 0xf4f4f4f4f4f4f4f4
def w211 : Nat := 0x4444444444444444
def w212 : Nat := 0xa0a0a0aaa0a0a0aa
def w213 : Nat := 0xddccffccddccffcc
def w214 : Nat := 0x2200222222002222
def w215 : Nat := 0x2200aaaa2200aaaa
def w216 : Nat := 0x8800888888008888
def w217 : Nat := 0xaaffaa00aaffaa00
def w218 : Nat := 0xaaaaaa00aaaaaa
def w219 : Nat := 0x88aa88aa88aa88aa
def w220 : Nat := 0xaaaa00aaaaaa00aa
def w221 : Nat := 0xff550000ff550000
def w222 : Nat := 0x3300332233003322
def w223 : Nat := 0xcceecccccceecccc
def w224 : Nat := 0x88ff888888ff8888
def w225 : Nat := 0xff002200ff0022
def w226 : Nat := 0x5f5f5f005f5f5f00
def w227 : Nat := 0xaa000000aa
def w228 : Nat := 0xdddd0000dddd0000
def w229 : Nat := 0xffff2222ffff2222
def w230 : Nat := 0xc0f0f0f0c0f0f0f0
def w231 : Nat := 0xcccccc00cccccc
def w232 : Nat := 0x3300000033000000
def w233 : Nat := 0xf3f0f3f0f3f0f3f0
def w234 : Nat := 0x3f003f003f003f00
def w235 : Nat := 0xaa22aa22aa22aa22
def w236 : Nat := 0xcc000000cc000000
def w237 : Nat := 0xf030f030f030f030
def w238 : Nat := 0xff00cc00ff00cc
def w239 : Nat := 0xaaaaaaaaaaaa0000
def w240 : Nat := 0xff00ff00aa00aa00
def w241 : Nat := 0xaa00aa00
def w242 : Nat := 0xaa00aa00ffffffff
def w243 : Nat := 0xaaaa0000ffff0000
def w244 : Nat := 0x5555555500000000
def w245 : Nat := 0xffffffff55ff55ff
def w246 : Nat := 0xf0f0c0c0f0f00000
def w247 : Nat := 0xeeee000000000000
def w248 : Nat := 0xf0f08080f0f08080
def w249 : Nat := 0xeeeeaaaaffffaaaa
def w250 : Nat := 0xffff5555ffffffff
def w251 : Nat := 0xaaaaffffaaaaaaaa
def w252 : Nat := 0xcc00ff00ff00ff00
def w253 : Nat := 0xff55ff55ff55ff
def w254 : Nat := 0x1111ffffffffffff
def w255 : Nat := 0xf0f0a000a000a000
def w256 : Nat := 0xf0f0fffff5ffffff
def w257 : Nat := 0xcccceecceecceecc
def w258 : Nat := 0xccccaaaaffffaaaa
def w259 : Nat := 0xf0f0aaaafafaaaaa
def w260 : Nat := 0xfafaffffaaaaaaaa
def w261 : Nat := 0xcccceeeeaaaaaaaa
def w262 : Nat := 0xcccceeeeffffeeee
def w263 : Nat := 0x70f77ff070f77ff
def w264 : Nat := 0xddddccccffff0000
def w265 : Nat := 0x5555aaaaaaaaaaaa
def w266 : Nat := 0xddffcceeddffccee
def w267 : Nat := 0x55ff00aaffffaaaa
def w268 : Nat := 0xf8f0880000000000
def w269 : Nat := 0xffffaaaa55ff00aa
def w270 : Nat := 0xfa00ff00aa00aa00
def w271 : Nat := 0xfaf0ffffaa00aa00
def w272 : Nat := 0xfcfceeeeffffeeee
def w273 : Nat := 0x55ffaaaaffffaaaa
def w274 : Nat := 0xddffccee55ff00aa

def Zcs : Nat := 9114861777597660798
def ZjS : List Nat := [0,1,2]
def Zwn : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
lemma ZdB : Zv Zcs ZjS Zwn = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zwo : List ZB := []
lemma ZrO : ∀ p ∈ Zwo, Zc true ZjS Zcs p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZBa : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zlc : ZH := (ZBa.map (ZK true Zwo),[],[[]],[1,2,3,4,5,6],[0,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzp : ZE true ZjS Zcs Zlc := Zy (Zt ZrO (by decide +kernel)) (by decide +kernel)
def Zzq : List Nat := [2,4,8,16,32,64]
def Zzr : List Nat := [1,128]
def Zwp := Zf Zlc.cuts
def Zwq := Zf (Zlc.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjT : ZD true ZjS Zcs Zwn Zlc 0 0 3 6 2 4 1365 4095 Zzq Zzr Zwp Zwq := Zu ZdB Zzp (by decide +kernel)
set_option maxRecDepth 16384 in
def ZpB : List (List Nat) := [[0,1,2,11,7,5,9,8,3,10,6,4,13,14,12]]
set_option maxRecDepth 16384 in
def ZjU : List (List Nat) := [[w27,w33,w4],[w44,w2,w155],[w1,w77,w176],[0x8a8a8a8a8a8a8a8a,w2,w4],[0x8c8c8c8c8c8c8c8c,w1,w4],[0xa2a2a2a2a2a2a2a2,w2,w4],[w1,w207,w2],[w1,0xc4c4c4c4c4c4c4c4,w4],[w1,w2,w208],[w1,w2,w209],[w1,w2,w210],[w1,0xcececececececece,w4],[w1,0xdcdcdcdcdcdcdcdc,w4],[0xaeaeaeaeaeaeaeae,w2,w4],[0xbabababababababa,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwr : Zr true Zcs 2 ZjU := Zi (nl := 0) (nx := []) (Zb ZpB 0 []) ZjT (Zq true Zcs 1) rfl rfl (by decide +kernel)
def Zws := Zf ZjU
set_option maxRecDepth 16384 in
lemma Zwt : 15 = ZjU.length := rfl
set_option maxRecDepth 16384 in
def ZjV : List (List Nat) := [[w120,w1,w2,w4],[w177,w1,w2,w4],[w88,w1,w2,w4],[w105,w1,w2,w4],[w211,w1,w2,w4],[w178,w1,w2,w4],[w27,w1,w2,w4],[w44,w1,w2,w4],[w1,w77,w2,w4],[w1,w2,w33,w4],[w1,w2,w4,w155],[w1,w2,w4,w176]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwu : Zr true Zcs 3 ZjV := Zi (nl := 15) (nx := Zws) (Zb ZpB 18 [0xb3ba982b7651b43,0x210210]) ZjT Zwr Zwt rfl (by decide +kernel)
def Zwv := Zf ZjV
set_option maxRecDepth 16384 in
lemma Zww : 12 = ZjV.length := rfl
set_option maxRecDepth 16384 in
def ZjW : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwx : Zr true Zcs 4 ZjW := Zi (nl := 12) (nx := Zwv) (Zb ZpB 12 [0x813750940b26a]) ZjT Zwu Zww rfl (by decide +kernel)
def ZCs := Zf ZjW
set_option maxRecDepth 16384 in
lemma ZCt : 1 = ZjW.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjX : ZN true ZjS Zcs 5 := Zs ZdB Zwx (by decide +kernel)

def ZcN : Nat := 3092894237917457132
def ZgE : List Nat := [0,1,2,3]
def Zwy : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
lemma ZjY : Zv ZcN ZgE Zwy = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zwz : Zc true ZgE ZcN (43690,5,[1,2,3],false) := Zk (w := 1) ZjY ZdB ZjX (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZpC : List ZB := [(43690,5,[1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrP : ∀ p ∈ ZpC, Zc true ZgE ZcN p := by
  intro p hp
  simp only [ZpC, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zwz
set_option maxRecDepth 16384 in
def ZBb : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zld : ZH := (ZBb.map (ZK true ZpC),[],[[]],[2,3,5,6,7,9,11,13],[0,1,4,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzs : ZE true ZgE ZcN Zld := Zy (Zt ZrP (by decide +kernel)) (by decide +kernel)
def Zzt : List Nat := [4,8,32,64,128,512,2048,8192]
def Zzu : List Nat := [1,2,16,256,1024,4096,16384,32768]
def ZwA := Zf Zld.cuts
def ZwB := Zf (Zld.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwC : ZD true ZgE ZcN Zwy Zld 1 1 255 8 8 256 72340172838076673 18446744073709551615 Zzt Zzu ZwA ZwB := Zu ZjY Zzs (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBc : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZjZ : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwD : Zr true ZcN 5 ZjZ := Zi (nl := 0) (nx := []) (Zb ZBc 2 [36832]) ZwC (Zq true ZcN 4) rfl rfl (by decide +kernel)
def ZCu := Zf ZjZ
set_option maxRecDepth 16384 in
lemma ZCv : 1 = ZjZ.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwE : ZN true ZgE ZcN 6 := Zs ZjY ZwD (by decide +kernel)

def Zct : Nat := 1736164148113840152
def Zka : List Nat := [0,1,2]
def ZwF : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
lemma ZgF : Zv Zct Zka ZwF = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZwG : List ZB := []
lemma ZrQ : ∀ p ∈ ZwG, Zc true Zka Zct p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZBd : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zle : ZH := (ZBd.map (ZK true ZwG),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzv : ZE true Zka Zct Zle := Zy (Zt ZrQ (by decide +kernel)) (by decide +kernel)
def Zzw : List Nat := [8,16]
def Zzx : List Nat := [1,2,4,32,64,128]
def ZwH := Zf Zle.cuts
def ZwI := Zf (Zle.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zkb : ZD true Zka Zct ZwF Zle 0 0 63 2 6 64 65 4095 Zzw Zzx ZwH ZwI := Zu ZgF Zzv (by decide +kernel)
set_option maxRecDepth 16384 in
def ZpD : List (List Nat) := [[0,1,2,11,10,8,5,3,9,4,7,6,12,13,14]]
set_option maxRecDepth 16384 in
def Zkc : List (List Nat) := [[w120,w178,w2],[w177,w105,w1],[w27,w33,w4],[w137,w2,w4],[0x3232323232323232,w1,w4],[0x4c4c4c4c4c4c4c4c,w1,w4],[0x5454545454545454,w2,w4],[0xa8a8a8a8a8a8a8a8,w2,w4],[w1,w207,w2],[w1,0xc8c8c8c8c8c8c8c8,w4],[w1,w2,w208],[w1,w2,w209],[w1,w2,w210],[w1,0xecececececececec,w4],[w2,0xeaeaeaeaeaeaeaea,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwJ : Zr true Zct 2 Zkc := Zi (nl := 0) (nx := []) (Zb ZpD 0 []) Zkb (Zq true Zct 1) rfl rfl (by decide +kernel)
def ZwK := Zf Zkc
set_option maxRecDepth 16384 in
lemma ZwL : 15 = Zkc.length := rfl
set_option maxRecDepth 16384 in
def Zkd : List (List Nat) := [[w120,w1,w2,w4],[w177,w1,w2,w4],[w88,w1,w2,w4],[w105,w1,w2,w4],[w211,w1,w2,w4],[w178,w1,w2,w4],[w27,w1,w2,w4],[w44,w1,w2,w4],[w1,w77,w2,w4],[w1,w2,w33,w4],[w1,w2,w4,w155],[w1,w2,w4,w176]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwM : Zr true Zct 3 Zkd := Zi (nl := 15) (nx := ZwK) (Zb ZpD 18 [0x73b62b2051b14310,764290]) Zkb ZwJ ZwL rfl (by decide +kernel)
def ZwN := Zf Zkd
set_option maxRecDepth 16384 in
lemma ZwO : 12 = Zkd.length := rfl
set_option maxRecDepth 16384 in
def Zke : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwP : Zr true Zct 4 Zke := Zi (nl := 12) (nx := ZwN) (Zb ZpD 12 [0x7135604a9280b]) Zkb ZwM ZwO rfl (by decide +kernel)
def ZCw := Zf Zke
set_option maxRecDepth 16384 in
lemma ZCx : 1 = Zke.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zlf : ZN true Zka Zct 5 := Zs ZgF ZwP (by decide +kernel)

def ZcO : Nat := 1781200831592798392
def ZgG : List Nat := [0,1,2,3]
def ZwQ : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
lemma Zkf : Zv ZcO ZgG ZwQ = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZwR : Zc true ZgG ZcO (65280,5,[0,1,2],false) := Zk (w := 8) Zkf ZgF Zlf (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZpE : List ZB := [(65280,5,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrR : ∀ p ∈ ZpE, Zc true ZgG ZcO p := by
  intro p hp
  simp only [ZpE, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZwR
set_option maxRecDepth 16384 in
def ZBe : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zlg : ZH := (ZBe.map (ZK true ZpE),[],[[]],[3,4,5,7,11,12],[0,1,2,6,8,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzy : ZE true ZgG ZcO Zlg := Zy (Zt ZrR (by decide +kernel)) (by decide +kernel)
def Zzz : List Nat := [8,16,32,128,2048,4096]
def ZzA : List Nat := [1,2,4,64,256,512,1024,8192,16384,32768]
def ZwS := Zf Zlg.cuts
def ZwT := Zf (Zlg.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwU : ZD true ZgG ZcO ZwQ Zlg 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 Zzz ZzA ZwS ZwT := Zu Zkf Zzy (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBf : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zkg : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwV : Zr true ZcO 5 Zkg := Zi (nl := 0) (nx := []) (Zb ZBf 2 [45024]) ZwU (Zq true ZcO 4) rfl rfl (by decide +kernel)
def ZCy := Zf Zkg
set_option maxRecDepth 16384 in
lemma ZCz : 1 = Zkg.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwW : ZN true ZgG ZcO 6 := Zs Zkf ZwV (by decide +kernel)

def ZcP : Nat := 571402921639282670
def ZgH : List Nat := [0,1,2,3]
def ZwX : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
lemma Zkh : Zv ZcP ZgH ZwX = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZwY : Zc true ZgH ZcP (3855,5,[0,1,3],false) := Zk (w := 0) Zkh ZdB ZjX (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZpF : List ZB := [(3855,5,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrS : ∀ p ∈ ZpF, Zc true ZgH ZcP p := by
  intro p hp
  simp only [ZpF, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZwY
set_option maxRecDepth 16384 in
def ZBg : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zlh : ZH := (ZBg.map (ZK true ZpF),[],[[]],[1,2,3,5,6,7,8,9,10],[0,4,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzB : ZE true ZgH ZcP Zlh := Zy (Zt ZrS (by decide +kernel)) (by decide +kernel)
def ZzC : List Nat := [2,4,8,32,64,128,256,512,1024]
def ZzD : List Nat := [1,16,2048,4096,8192,16384,32768]
def ZwZ := Zf Zlh.cuts
def Zxa := Zf (Zlh.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxb : ZD true ZgH ZcP ZwX Zlh 1 1 127 9 7 128 72624976668147841 9223372036854775807 ZzC ZzD ZwZ Zxa := Zu Zkh ZzB (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBh : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zki : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxc : Zr true ZcP 5 Zki := Zi (nl := 0) (nx := []) (Zb ZBh 2 [36832]) Zxb (Zq true ZcP 4) rfl rfl (by decide +kernel)
def ZCA := Zf Zki
set_option maxRecDepth 16384 in
lemma ZCB : 1 = Zki.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxd : ZN true ZgH ZcP 6 := Zs Zkh Zxc (by decide +kernel)

def ZcQ : Nat := 272471935047697352
def ZgI : List Nat := [0,1,2,3]
def Zxe : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8)]
set_option maxHeartbeats 0 in
lemma Zkj : Zv ZcQ ZgI Zxe = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zxf : Zc true ZgI ZcQ (21845,5,[1,2,3],false) := Zk (w := 0) Zkj ZgF Zlf (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZpG : List ZB := [(21845,5,[1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrT : ∀ p ∈ ZpG, Zc true ZgI ZcQ p := by
  intro p hp
  simp only [ZpG, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zxf
set_option maxRecDepth 16384 in
def ZBi : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zli : ZH := (ZBi.map (ZK true ZpG),[],[[]],[3,6,7,8,9],[0,1,2,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzE : ZE true ZgI ZcQ Zli := Zy (Zt ZrT (by decide +kernel)) (by decide +kernel)
def ZzF : List Nat := [8,64,128,256,512]
def ZzG : List Nat := [1,2,4,16,32,1024,2048,4096,8192,16384,32768]
def Zxg := Zf Zli.cuts
def Zxh := Zf (Zli.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxi : ZD true ZgI ZcQ Zxe Zli 1 1 2047 5 11 2048 17600780175361 36028797018963967 ZzF ZzG Zxg Zxh := Zu Zkj ZzE (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBj : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zkk : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxj : Zr true ZcQ 5 Zkk := Zi (nl := 0) (nx := []) (Zb ZBj 2 [53216]) Zxi (Zq true ZcQ 4) rfl rfl (by decide +kernel)
def ZCC := Zf Zkk
set_option maxRecDepth 16384 in
lemma ZCD : 1 = Zkk.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxk : ZN true ZgI ZcQ 6 := Zs Zkj Zxj (by decide +kernel)

def ZdC : Nat := 7378697629483820646
def Zkl : List Nat := [0,1]
def Zxl : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
lemma ZcR : Zv ZdC Zkl Zxl = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zxm : List ZB := []
lemma ZrU : ∀ p ∈ Zxm, Zc true Zkl ZdC p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZBk : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zlj : ZH := (ZBk.map (ZK true Zxm),[],[[]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzH : ZE true Zkl ZdC Zlj := Zy (Zt ZrU (by decide +kernel)) (by decide +kernel)
def ZzI : List Nat := [2,4]
def ZzJ : List Nat := [1,8]
def Zxn := Zf Zlj.cuts
def Zxo := Zf (Zlj.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxp : ZD true Zkl ZdC Zxl Zlj 0 0 3 2 2 4 5 15 ZzI ZzJ Zxn Zxo := Zu ZcR ZzH (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBl : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zkm : List (List Nat) := [[w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxq : Zr true ZdC 2 Zkm := Zi (nl := 0) (nx := []) (Zb ZBl 0 []) Zxp (Zq true ZdC 1) rfl rfl (by decide +kernel)
def ZCE := Zf Zkm
set_option maxRecDepth 16384 in
lemma ZCF : 1 = Zkm.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZgJ : ZN true Zkl ZdC 3 := Zs ZcR Zxq (by decide +kernel)

def ZcS : Nat := 3182967604875373612
def ZgK : List Nat := [0,1,2]
def Zxr : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
lemma ZgL : Zv ZcS ZgK Zxr = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zxs : Zc true ZgK ZcS (170,3,[1,2],false) := Zk (w := 1) ZgL ZcR ZgJ (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZpH : List ZB := [(170,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrV : ∀ p ∈ ZpH, Zc true ZgK ZcS p := by
  intro p hp
  simp only [ZpH, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zxs
set_option maxRecDepth 16384 in
def ZBm : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zlk : ZH := (ZBm.map (ZK true ZpH),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzK : ZE true ZgK ZcS Zlk := Zy (Zt ZrV (by decide +kernel)) (by decide +kernel)
def ZzL : List Nat := [4,8,32]
def ZzM : List Nat := [1,2,16,64,128]
def Zxt := Zf Zlk.cuts
def Zxu := Zf (Zlk.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxv : ZD true ZgK ZcS Zxr Zlk 1 1 31 3 5 32 1057 32767 ZzL ZzM Zxt Zxu := Zu ZgL ZzK (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBn : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zkn : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxw : Zr true ZcS 3 Zkn := Zi (nl := 0) (nx := []) (Zb ZBn 2 [480]) Zxv (Zq true ZcS 2) rfl rfl (by decide +kernel)
def ZCG := Zf Zkn
set_option maxRecDepth 16384 in
lemma ZCH : 1 = Zkn.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpI : ZN true ZgK ZcS 4 := Zs ZgL Zxw (by decide +kernel)

def ZcT : Nat := 3237011625050123500
def ZgM : List Nat := [0,1,2,3]
def Zxx : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
lemma Zko : Zv ZcT ZgM Zxx = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zxy : Zc true ZgM ZcT (65280,4,[0,1,2],false) := Zk (w := 8) Zko ZgL ZpI (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZpJ : List ZB := [(65280,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrW : ∀ p ∈ ZpJ, Zc true ZgM ZcT p := by
  intro p hp
  simp only [ZpJ, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zxy
set_option maxRecDepth 16384 in
def ZBo : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zll : ZH := (ZBo.map (ZK true ZpJ),[],[[]],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzN : ZE true ZgM ZcT Zll := Zy (Zt ZrW (by decide +kernel)) (by decide +kernel)
def ZzO : List Nat := [4,8,32,64,128,1024,2048,8192]
def ZzP : List Nat := [1,2,16,256,512,4096,16384,32768]
def Zxz := Zf Zll.cuts
def ZxA := Zf (Zll.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxB : ZD true ZgM ZcT Zxx Zll 1 1 255 8 8 256 72340172838076673 18446744073709551615 ZzO ZzP Zxz ZxA := Zu Zko ZzN (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBp : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zkp : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxC : Zr true ZcT 4 Zkp := Zi (nl := 0) (nx := []) (Zb ZBp 2 [1504]) ZxB (Zq true ZcT 3) rfl rfl (by decide +kernel)
def ZCI := Zf Zkp
set_option maxRecDepth 16384 in
lemma ZCJ : 1 = Zkp.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxD : ZN true ZgM ZcT 5 := Zs Zko ZxC (by decide +kernel)

def ZdD : Nat := 16918593107414149834
def Zkq : List Nat := [0,1,2,3]
def ZxE : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
lemma ZgN : Zv ZdD Zkq ZxE = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZxF : List ZB := []
lemma ZrX : ∀ p ∈ ZxF, Zc true Zkq ZdD p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZBq : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zlm : ZH := (ZBq.map (ZK true ZxF),[],[[]],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzQ : ZE true Zkq ZdD Zlm := Zy (Zt ZrX (by decide +kernel)) (by decide +kernel)
def ZzR : List Nat := [2,8,64,128,512,2048,8192,16384,32768]
def ZzS : List Nat := [1,4,16,32,256,1024,4096]
def ZxG := Zf Zlm.cuts
def ZxH := Zf (Zlm.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxI : ZD true Zkq ZdD ZxE Zlm 0 0 127 9 7 128 72624976668147841 9223372036854775807 ZzR ZzS ZxG ZxH := Zu ZgN ZzQ (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBr : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zkr : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxJ : Zr true ZdD 3 Zkr := Zi (nl := 0) (nx := []) (Zb ZBr 0 []) ZxI (Zq true ZdD 2) rfl rfl (by decide +kernel)
def ZCK := Zf Zkr
set_option maxRecDepth 16384 in
lemma ZCL : 1 = Zkr.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zln : ZN true Zkq ZdD 4 := Zs ZgN ZxJ (by decide +kernel)

def ZbL : Nat := 7957419012188434030
def ZcY : List Nat := [0,1,2]
def ZqW : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
lemma Zcu : Zv ZbL ZcY ZqW = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZrY : Zc true ZcY ZbL (240,3,[0,1],false) := Zk (w := 4) Zcu ZcR ZgJ (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlo : List ZB := [(240,3,[0,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpK : ∀ p ∈ Zlo, Zc true ZcY ZbL p := by
  intro p hp
  simp only [Zlo, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZrY
set_option maxRecDepth 16384 in
def ZzT : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiJ : ZH := (ZzT.map (ZK true Zlo),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxK : ZE true ZcY ZbL ZiJ := Zy (Zt ZpK (by decide +kernel)) (by decide +kernel)
def ZxL : List Nat := [2,4,8,32,64]
def ZxM : List Nat := [1,16,128]
def ZrZ := Zf ZiJ.cuts
def Zsa := Zf (ZiJ.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsb : ZD true ZcY ZbL ZqW ZiJ 1 1 7 5 3 8 4681 32767 ZxL ZxM ZrZ Zsa := Zu Zcu ZxK (by decide +kernel)
set_option maxRecDepth 16384 in
def ZzU : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgO : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsc : Zr true ZbL 3 ZgO := Zi (nl := 0) (nx := []) (Zb ZzU 2 [480]) Zsb (Zq true ZbL 2) rfl rfl (by decide +kernel)
def ZBs := Zf ZgO
set_option maxRecDepth 16384 in
lemma ZBt : 1 = ZgO.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZiK : ZN true ZcY ZbL 4 := Zs Zcu Zsc (by decide +kernel)

def Zcv : Nat := 12442509728149187756
def ZdV : List Nat := [0,1,2]
def ZqX : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
lemma Zbg : Zv Zcv ZdV ZqX = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZqY : List ZB := []
lemma ZpL : ∀ p ∈ ZqY, Zc true ZdV Zcv p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZzV : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZiL : ZH := (ZzV.map (ZK true ZqY),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxN : ZE true ZdV Zcv ZiL := Zy (Zt ZpL (by decide +kernel)) (by decide +kernel)
def ZxO : List Nat := [4,8,32,128]
def ZxP : List Nat := [1,2,16,64]
def Zsd := Zf ZiL.cuts
def Zse := Zf (ZiL.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsf : ZD true ZdV Zcv ZqX ZiL 0 0 15 4 4 16 4369 65535 ZxO ZxP Zsd Zse := Zu Zbg ZxN (by decide +kernel)
set_option maxRecDepth 16384 in
def ZzW : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgP : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsg : Zr true Zcv 2 ZgP := Zi (nl := 0) (nx := []) (Zb ZzW 0 []) Zsf (Zq true Zcv 1) rfl rfl (by decide +kernel)
def ZBu := Zf ZgP
set_option maxRecDepth 16384 in
lemma ZBv : 1 = ZgP.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZbM : ZN true ZdV Zcv 3 := Zs Zbg Zsg (by decide +kernel)

def Zcw : Nat := 3327647950551526958
def ZdW : List Nat := [0,1,2]
def ZqZ : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
lemma Zak : Zv Zcw ZdW ZqZ = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zra : List ZB := []
lemma ZpM : ∀ p ∈ Zra, Zc true ZdW Zcw p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZzX : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZiM : ZH := (ZzX.map (ZK true Zra),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxQ : ZE true ZdW Zcw ZiM := Zy (Zt ZpM (by decide +kernel)) (by decide +kernel)
def ZxR : List Nat := [2,4,8,32]
def ZxS : List Nat := [1,16,64,128]
def Zsh := Zf ZiM.cuts
def Zsi := Zf (ZiM.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsj : ZD true ZdW Zcw ZqZ ZiM 0 0 15 4 4 16 4369 65535 ZxR ZxS Zsh Zsi := Zu Zak ZxQ (by decide +kernel)
set_option maxRecDepth 16384 in
def ZzY : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgQ : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsk : Zr true Zcw 2 ZgQ := Zi (nl := 0) (nx := []) (Zb ZzY 0 []) Zsj (Zq true Zcw 1) rfl rfl (by decide +kernel)
def ZBw := Zf ZgQ
set_option maxRecDepth 16384 in
lemma ZBx : 1 = ZgQ.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zan : ZN true ZdW Zcw 3 := Zs Zak Zsk (by decide +kernel)

def ZbN : Nat := 1880844493789993498
def ZcZ : List Nat := [0,1,2]
def Zrb : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
lemma ZdX : Zv ZbN ZcZ Zrb = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zsl : Zc true ZcZ ZbN (51,3,[0,2],false) := Zk (w := 0) ZdX ZcR ZgJ (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlp : List ZB := [(51,3,[0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpN : ∀ p ∈ Zlp, Zc true ZcZ ZbN p := by
  intro p hp
  simp only [Zlp, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zsl
set_option maxRecDepth 16384 in
def ZzZ : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiN : ZH := (ZzZ.map (ZK true Zlp),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxT : ZE true ZcZ ZbN ZiN := Zy (Zt ZpN (by decide +kernel)) (by decide +kernel)
def ZxU : List Nat := [2,8,16]
def ZxV : List Nat := [1,4,32,64,128]
def Zsm := Zf ZiN.cuts
def Zsn := Zf (ZiN.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zso : ZD true ZcZ ZbN Zrb ZiN 1 1 31 3 5 32 1057 32767 ZxU ZxV Zsm Zsn := Zu ZdX ZxT (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAa : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgR : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsp : Zr true ZbN 3 ZgR := Zi (nl := 0) (nx := []) (Zb ZAa 2 [480]) Zso (Zq true ZbN 2) rfl rfl (by decide +kernel)
def ZBy := Zf ZgR
set_option maxRecDepth 16384 in
lemma ZBz : 1 = ZgR.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrc : ZN true ZcZ ZbN 4 := Zs ZdX Zsp (by decide +kernel)

def ZU : Nat := 171042811995466376
def Zae : List Nat := [0,1,2,3,4]
def Zrd : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,17,21),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
lemma Zah : Zv ZU Zae Zrd = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zsq : Zc true Zae ZU (252645135,6,[0,4,1,3],false) := Zk (w := 0) Zah ZjY ZwE (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsr : Zc true Zae ZU (858993459,6,[0,3,4,2],false) := Zk (w := 0) Zah Zkf ZwW (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zss : Zc true Zae ZU (2863311530,6,[1,3,2,4],false) := Zk (w := 1) Zah Zkh Zxd (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zst : Zc true Zae ZU (4042322160,6,[1,0,3,4],false) := Zk (w := 4) Zah Zkj Zxk (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsu : Zc true Zae ZU (16711935,5,[1,4,0,2],false) := Zk (w := 0) Zah Zko ZxD (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsv : Zc true Zae ZU (4294901760,4,[3,2,0,1],true) := Zk (w := 16) Zah ZgN Zln (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsw : Zc true Zae ZU (13369548,4,[0,4,2],false) := Zk (w := 2) Zah Zcu ZiK (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsx : Zc true Zae ZU (168430090,5,[1,3,4],false) := Zk (w := 1) Zah ZdB ZjX (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsy : Zc true Zae ZU (808464432,5,[0,3,4],false) := Zk (w := 4) Zah ZgF Zlf (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsz : Zc true Zae ZU (858980352,3,[2,3,0],true) := Zk (w := 16) Zah Zbg ZbM (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZpO : Zc true Zae ZU (572662306,3,[3,4,2],false) := Zk (w := 1) Zah Zak Zan (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZpP : Zc true Zae ZU (3233857728,4,[0,3,4],false) := Zk (w := 6) Zah ZdX Zrc (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZpQ : Zc true Zae ZU (12583104,3,[0,4],false) := Zk (w := 6) Zah ZcR ZgJ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZpR : Zc true Zae ZU (11141290,3,[1,4,2],false) := Zk (w := 1) Zah Zak Zan (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZpS : Zc true Zae ZU (202116108,3,[0,4,3],false) := Zk (w := 2) Zah Zak Zan (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlq : List ZB := [(252645135,6,[0,4,1,3],false),(858993459,6,[0,3,4,2],false),(2863311530,6,[1,3,2,4],false),(4042322160,6,[1,0,3,4],false),(16711935,5,[1,4,0,2],false),(4294901760,4,[3,2,0,1],true),(13369548,4,[0,4,2],false),(168430090,5,[1,3,4],false),(808464432,5,[0,3,4],false),(858980352,3,[2,3,0],true),(572662306,3,[3,4,2],false),(3233857728,4,[0,3,4],false),(12583104,3,[0,4],false),(11141290,3,[1,4,2],false),(202116108,3,[0,4,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpT : ∀ p ∈ Zlq, Zc true Zae ZU p := by
  intro p hp
  simp only [Zlq, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Zsq
  · exact Zsr
  · exact Zss
  · exact Zst
  · exact Zsu
  · exact Zsv
  · exact Zsw
  · exact Zsx
  · exact Zsy
  · exact Zsz
  · exact ZpO
  · exact ZpP
  · exact ZpQ
  · exact ZpR
  · exact ZpS
set_option maxRecDepth 16384 in
def ZAb : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(1,[(1,1,2)]),(2,[(1,1,3)]),(0,[(1,1,3)]),(3,[(1,2,3)]),(5,[]),(2,[(3,1,3)]),(6,[]),(1,[(3,1,2)]),(0,[(2,1,3)]),(3,[(3,2,3)]),(3,[(0,0,1)]),(7,[]),(8,[]),(1,[(0,1,2)]),(7,[(0,1,2)]),(8,[(0,1,2)]),(9,[]),(7,[(1,1,2)]),(8,[(1,1,2),(0,0,3)]),(2,[(2,1,3),(1,0,4)]),(2,[(2,1,3)]),(2,[(3,1,3),(1,0,4)]),(7,[(3,1,2),(1,0,3)]),(8,[(3,1,2)]),(7,[(3,1,2)]),(2,[(2,0,3)]),(2,[(2,0,3),(1,1,4)]),(1,[(3,0,2)]),(2,[(0,0,3)]),(7,[(0,0,2)]),(8,[(3,0,2)]),(10,[]),(7,[(2,0,2)]),(11,[]),(7,[(2,0,2),(1,1,3)]),(11,[(3,1,2)]),(12,[]),(7,[(3,1,2),(2,0,3)]),(0,[(3,1,3)]),(0,[(1,2,3)]),(2,[(1,0,1)]),(0,[(1,2,3),(0,0,4)]),(1,[(0,0,3),(0,0,1)]),(0,[(3,2,3)]),(2,[(3,0,1)]),(0,[(3,2,3),(1,1,4)]),(0,[(3,2,3),(2,1,4)]),(0,[(1,1,2)]),(2,[(1,0,3)]),(0,[(2,1,2)]),(2,[(3,0,3)]),(2,[(2,1,3),(1,2,4)]),(0,[(3,1,3),(1,2,4)]),(1,[(2,0,1)]),(13,[]),(1,[(0,0,2),(1,1,4)]),(1,[(0,0,2)]),(14,[]),(3,[(0,1,3)]),(1,[(0,0,2),(2,1,4)]),(7,[(2,1,2)]),(1,[(0,0,1)]),(7,[(1,0,1)]),(7,[(3,0,1)]),(7,[(3,0,1),(1,2,3)]),(7,[(3,0,1),(2,2,3)]),(7,[(1,0,2)]),(7,[(3,0,2)]),(7,[(2,1,2),(1,0,3)])]
set_option maxRecDepth 16384 in
def ZiO : ZH := (ZAb.map (ZK true Zlq),[],[[]],[3,7,9,11,13,15,16,17,18,19,20,22,25],[0,1,2,4,5,6,8,10,12,14,21,23,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxW : ZE true Zae ZU ZiO := Zy (Zt ZpT (by decide +kernel)) (by decide +kernel)
def ZxX : List Nat := [8,128,512,2048,8192,32768,65536,131072,262144,524288,1048576,4194304,33554432]
def ZxY : List Nat := [1,2,4,16,32,64,256,1024,4096,16384,2097152,8388608,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def ZsA := Zf ZiO.cuts
def ZsB := Zf (ZiO.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zcg : ZD true Zae ZU Zrd ZiO 75 75 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) ZxX ZxY ZsA ZsB := Zu Zah ZxW (by decide +kernel)
set_option maxRecDepth 16384 in
def ZdY : List (List Nat) := [[42,17,22,12,18,23,30,11,60,20,3,63,37,13,39,29],[66,26,10,2,28,7,36,62,56,68,46,54,72,69,35,5],[1,75,76,44,34,77,78,79,59,73,81,80,82,6,31,83],[61,86,85,87,84,74,88,89,93,27,90,91,92,4,64,45],[53,97,94,98,100,102,101,95,96,38,99,47,70,49,106,105],[25,103,104,50,19,8,32,107,14,55,108,24,71,40,0,110],[111,109,113,112,16,114,120,122,121,130,126,127,129,128,125,131],[132,136,134,123,135,124,133,115,119,118,116,117,58,146,153,141],[137,139,165,174,147,144,160,166,175,140,138,151,148,167,145,164],[162,152,173,172,180,178,177,154,159,155,156,161,163,157,158,181],[171,142,149,179,176,170,169,143,150,168,33,65,51,57,182,185],[184,186,9,183,48,52,41,43,192,191,208,235,193,221,226,195],[206,197,223,198,15,233,21,216,218,217,209,187,231,229,194,196],[224,228,227,199,230,211,214,203,212,215,189,213,225,190,219,204],[210,67,201,205,234,207,202,188,200,232,220,222]]
set_option maxRecDepth 16384 in
def ZgS : List (List Nat) := [[w21,w92,w15,w2,w5],[w92,w15,w2,w5,w42],[w21,w44,w121,w2,w0],[w21,w44,w1,w106,w0],[w21,w121,w15,w2,w4],[w21,w15,w1,w106,w4],[w179,w44,w1,w2,w0],[w180,w58,w4,w5,w0],[w181,w1,w4,w0,w42],[w182,w58,w4,w5,w0],[w44,w58,w93,w5,w0],[w44,w58,w73,w5,w0],[w212,w94,w2,w5,w0],[w54,w21,w180,w4,w5],[w156,w56,w1,w2,w5],[w21,w15,w1,w213,w4],[w214,w44,w58,w5,w0],[w215,w44,w2,w5,w0],[0x55aaff0055aaff00,w1,w2,w4,w0],[w56,w58,w2,w5,w0],[w56,w121,w2,w5,w0],[w56,w1,w2,w5,w128],[w56,w1,w106,w5,w0],[w56,w1,w73,w5,w0],[w216,w44,w58,w5,w0],[w92,w58,w2,w5,w0],[w92,w94,w2,w5,w0],[w1,w217,w93,w4,w0],[w56,w1,0xccdfccccccdfcccc,w5,w0],[w56,w1,0xecccffccecccffcc,w5,w0],[0x5f5f13005f5f1300,w1,w2,w5,w0],[0xa0a0ffeca0a0ffec,w1,w2,w5,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsC : Zr true ZU 4 ZgS := Zi (nl := 0) (nx := []) (Zb ZdY 4 [544]) Zcg (Zq true ZU 3) rfl rfl (by decide +kernel)
def ZsD := Zf ZgS
set_option maxRecDepth 16384 in
lemma ZsE : 32 = ZgS.length := rfl
set_option maxRecDepth 16384 in
def ZgT : List (List Nat) := [[w54,w21,w15,w2,w4,w5],[w21,w120,w1,w2,w0,w42],[w21,w88,w1,w4,w0,w42],[w21,w44,w1,w2,w0,w42],[w21,w15,w1,w2,w4,w42],[w86,w70,w1,w2,w5,w0],[w86,w58,w2,w4,w5,w0],[w86,w1,w2,w4,w97,w0],[w54,w21,w70,w1,w2,w5],[w54,w21,w53,w1,w2,w4],[w54,w21,w1,w2,w4,w46],[w54,w129,w15,w2,w5,w0],[w71,w21,w44,w1,w2,w0],[w71,w21,w15,w1,w2,w4],[w81,w21,w70,w1,w2,w0],[w81,w58,w2,w4,w5,w0],[w81,w94,w2,w4,w5,w0],[w218,w15,w2,w4,w5,w0],[w21,w70,w15,w1,w2,w5],[w21,w53,w44,w1,w2,w0],[w21,w53,w15,w1,w2,w4],[w21,w53,w1,w2,w13,w0],[w21,w44,w1,w2,w46,w0],[w21,w15,w1,w2,w4,w46],[w21,w94,w1,w2,w4,w0],[w21,w1,w2,w13,w46,w0],[w21,w1,w2,w4,w97,w0],[w21,w1,w73,w4,w0,w42],[w70,w15,w1,w2,w5,w42],[0x88aa000088aa0000,w1,w2,w4,w5,w0],[w44,w1,w2,w32,w0,w42],[w92,w15,w2,w5,w0],[w58,w15,w2,w4,w5,w0],[0xaa880000aa880000,w1,w2,w4,w5,w0],[w54,w21,w1,w93,w4,w5],[w54,w21,w1,w2,w183,w5],[w54,w21,w1,w73,w4,w5],[w54,w1,w2,w130,w4,w5],[w54,w1,w73,w4,w5,w0],[w71,w56,w1,w2,w5,w0],[w156,w44,w1,w2,w5,w0],[w86,w129,w1,w2,w5,w0],[w86,w184,w1,w2,w4,w0],[w86,w1,w93,w4,w5,w0],[w86,w1,w73,w4,w5,w0],[w81,w21,w58,w2,w4,w0],[w81,w21,w1,w93,w4,w0],[w81,w21,w1,w73,w4,w0],[w21,w129,w15,w1,w2,w5],[w21,w184,w15,w1,w2,w4],[w21,w56,w1,w2,w5,w0],[w21,w219,w1,w2,w4,w0],[w21,w44,w58,w2,w5,w0],[w21,w44,w1,w93,w5,w0],[w21,w44,w1,w73,w5,w0],[w21,w92,w1,w2,w5,w0],[w21,w6,w1,w93,w4,w0],[w21,w58,w15,w2,w4,w5],[w21,w121,w1,w2,w4,w0],[w21,w15,w1,w93,w4,w5],[w21,w15,w1,w2,w4,w97],[w21,w15,w1,w73,w4,w5],[w21,w220,w1,w2,w4,w0],[w21,w1,w93,w13,w5,w0],[w21,w1,w106,w4,w0],[w21,w1,w73,w13,w5,w0],[w179,w1,w2,w4,w0],[w129,w15,w1,w2,w5,w42],[w129,w1,w2,w5,w97,w0],[w70,w58,w1,w2,w5,w0],[w70,w94,w1,w2,w5,w0],[w70,w1,w2,w5,w107,w0],[w70,w1,w2,w5,w221,w0],[w70,w1,w2,w5,w97,w0],[w185,w15,w1,w2,w5,w42],[w185,w94,w1,w2,w5,w0],[w88,w92,w5,w0],[w53,w56,w1,w2,w5,w0],[w53,w1,w2,w4,w107,w0],[w122,w56,w1,w2,w5,w0],[w56,w1,w2,w32,w5,w0],[w56,w1,w2,w5,w46,w0],[w56,w1,w2,w5,w0,w24],[w56,w1,w2,w5,w0,w42],[w27,w94,w4,w5,w0],[w44,w58,w2,w5,w0],[w44,w121,w2,w5,w0],[w44,w1,w2,w130,w5,w0],[w44,w1,w2,w5,w128,w0],[w44,w1,w2,w5,w0,w138],[w44,w1,w106,w5,w0],[w44,w1,w73,w5,w0],[w92,w1,w2,w5,w0,w42],[w35,w1,w2,w4,w97,w0],[w58,w1,w93,w4,w5,w0],[w58,w1,w73,w4,w5,w0],[w121,w15,w2,w4,w5,w0],[w15,w1,w2,w130,w4,w5],[w15,w1,w2,w4,w5,w138],[w15,w1,w106,w4,w5,w0],[w15,w1,w73,w4,w5,w0],[w94,w1,w2,w4,w32,w0],[w1,w2,w130,w13,w5],[w1,w2,w130,w13,w5,w0],[w1,w2,w13,w5,w128,w0],[w1,w2,w13,w5,w138],[w1,w2,w4,w32,w97,w0],[w1,w2,w4,w107,w46,w0],[w1,w2,w183,w5,w107,w0],[w1,w2,0xf0f0ff00f0f0ff00,w5,w0],[w1,w106,w13,w5,w0],[w1,w73,w13,w5,w0],[w54,w222,w1,w4,w5,w0],[0x22aaaa0022aaaa,w1,w2,w4,w5,w0],[0x5f0000005f0000,w56,w1,w2,w5,w0],[0xa000aa00a000aa,w92,w1,w2,w5,w0],[w86,w1,0xcc44cccccc44cccc,w4,w5,w0],[w86,w1,w223,w4,w5,w0],[w21,w179,w1,w2,w4,w0],[w21,w180,w1,w4,w5,w0],[w21,w181,w1,w4,w5,w0],[w21,w182,w1,w4,w5,w0],[w21,w224,w1,w4,w5,w0],[w21,w1,w217,w2,w4,w0],[w225,w88,w1,w4,w0],[w225,w1,w2,w4,w0],[0xa0a0a000a0a0a00,w94,w1,w2,w5,w0],[0xf0a0f000f0a0f00,w1,w2,w5,w97,w0],[0x1313000013130000,w56,w1,w2,w5,w0],[w214,w58,w1,w4,w5,w0],[w215,w1,w2,w4,w5,w0],[w181,w1,w4,w5,w0],[w222,w1,w4,w5,w107,w0],[0x3300bbaa3300bbaa,w1,w2,w4,w5,w0],[0x5544ffcc5544ffcc,w1,w2,w4,w5,w0],[0x5577000055770000,w1,w2,w4,w5,w0],[w108,0x8800cccc8800cccc,w1,w4,w5,w0],[0x5f0000005f000000,w56,w1,w2,w5,w0],[w56,0xa000ff00a000ff00,w1,w2,w5,w0],[w56,w1,w2,0xdfdfccccdfdfcccc,w5,w0],[w56,w1,w2,w5,0xff5fff00ff5fff00,w0],[0x5f5f4c4c5f5f4c4c,w1,w2,w5,w0],[w226,w1,w2,w5,w0],[w226,w1,w2,w5,w0,w42],[w216,w58,w1,w4,w5,w0],[0x8888aa888888aa88,w1,w4,w5,w0],[0x8888ff888888ff88,w1,w4,w5,w0],[w182,w1,w4,w5,w0],[w224,w1,w4,w5,w0],[w212,w1,w2,w5,w0,w42],[w92,w1,w2,w5,0xffa0ffaaffa0ffaa,w0],[0xa0a0ffa0a0a0ffa0,w1,w2,w5,w0],[w15,w1,w2,0xdd00ff00dd00ff00,w4,w0],[w15,w1,w2,w4,0xff22ff00ff22ff00,w0],[w15,w1,w223,w4,w5,w0],[w15,w1,w213,w4,w5,w0],[0xaaaa0022aaaa0022,w1,w2,w4,w5,w0],[0xaaaa2200aaaa2200,w1,w2,w4,w5,w0],[w1,0xbbaa3300bbaa3300,w2,w4,w5,w0],[w1,0xcc00cc88cc00cc88,w4,w5,w107,w0],[w1,w2,w4,w5,0xffcc5544ffcc5544,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsF : Zr true ZU 5 ZgT := Zi (nl := 32) (nx := ZsD) (Zb ZdY 391 [0xe15d5d3405c34d5c,0x46c0e03320dbcfc1,0xd4b4b22ccac44b22,0x11e01e1fc37c05d5,0xf50b00bbd666c7c1,0x40cd43b5c31fbb60,0xc0ed21b5d9b07fdd,0x6da3bb80f70f1fd6,0xf146ded3b7d1b7d,0x3ccac3a0f6c00409,0xbc020020e020eded,0xc220fc02201e20d0,0xf5b5b0290f5b5b7,0xde028d555b5b042b,0xcdd0f1c0f41e01e1,0xe61e202f5338ce0f,0xf4e01f00ff0f70f0,0x7fac0097f0e0fbc0,0x17f17fd0f3b10faa,0x60f0e14f3b3b441f,0x80f0e9bbc051f51f,0xd1b0f7c05b5beded,0xe0b6d9d027d1d02d,0xf200b0d201e0bcc0,0xe4b0e0b4b01e12,0xb0440e7b4e11f4b0,0xb0e7b4ead2e201e5,0xbb61fbb10b2e03e9,0x1d1b0e02045d3009,0xf209d9b2b2b4d3bd,0x2e1b30e22f331ba0,0x232eb1f223b7f22f,0xf9d23c102f8d12e,0x34d0c7f9e1b10f30,0xbb71f63eded10034,0x1d05c5e53bbb5c1e,0x21e51f3e28800f0f,0xe9b09b009b9b001e,0x20f041e058d554b6,0x327f27f32f32f20f,0x200b00b00b00b07f,0x102f02f100b0bfd,3]) Zcg ZsC ZsE rfl (by decide +kernel)
def ZsG := Zf ZgT
set_option maxRecDepth 16384 in
lemma ZsH : 161 = ZgT.length := rfl
set_option maxRecDepth 16384 in
def ZgU : List (List Nat) := [[w54,w15,w2,w4,w5,w0],[w21,w1,w2,w4,w5,w0,w42],[w21,w1,w2,w4,w0,w42],[w227,w1,w2,w4,w5,w0],[w86,w1,w2,w4,w5,w0],[w54,w21,w1,w2,w4,w5],[w54,w21,w1,w2,w4,w5,w0],[w54,w70,w1,w2,w5,w0],[w54,w53,w1,w2,w4,w5,w0],[w54,w1,w2,w4,w32,w5,w0],[w54,w1,w2,w4,w5,w46,w0],[w54,w1,w2,w4,w5,w42],[w71,w21,w1,w2,w4,w0],[w71,w27,w1,w4,w5,w0],[w71,w44,w1,w2,w5,w0],[w71,w15,w1,w2,w4,w5,w0],[w71,w1,w2,w13,w5,w0],[w81,w21,w1,w2,w4,w5,w0],[w81,w21,w1,w2,w4,w0],[w81,w70,w1,w2,w5,w0],[w81,w1,w2,w4,w32,w0],[w81,w1,w2,w4,w5,w0,w42],[w21,w120,w1,w2,w5,w0],[w21,w70,w1,w2,w5,w0],[w21,w88,w1,w4,w5,w0],[w21,w53,w1,w2,w4,w0],[w21,w27,w1,w4,w5,w0],[w21,w44,w1,w2,w5,w0],[w21,w6,w1,w2,w4,w0],[w21,w15,w1,w2,w4,w5],[w21,w15,w1,w2,w4,w5,w0],[w21,w1,w2,w13,w5,w0],[w21,w1,w2,w4,w5,w0],[w21,w1,w2,w4,w46,w0],[w120,w1,w2,w5,w0,w42],[w70,w88,w1,w5,w0],[w70,w15,w1,w2,w5,w0],[w70,w1,w2,w5,w0,w42],[w88,w1,w4,w5,w0,w42],[w53,w44,w1,w2,w5,w0],[w53,w15,w1,w2,w4,w5,w0],[w53,w1,w2,w13,w5,w0],[w122,w44,w1,w2,w5,w0],[w122,w15,w1,w2,w4,w5,w0],[w122,w1,w2,w13,w5,w0],[w27,w1,w4,w32,w5,w0],[w27,w1,w4,w5,w0,w42],[w44,w1,w2,w32,w5,w0],[w44,w1,w2,w5,w46,w0],[w44,w1,w2,w5,w0,w24],[w44,w1,w2,w5,w0,w42],[w15,w1,w2,w4,w32,w5,w0],[w15,w1,w2,w4,w5,w46,w0],[w15,w1,w2,w4,w5,w0,w24],[w15,w1,w2,w4,w5,w0,w42],[w15,w1,w2,w4,w5,w42],[w1,w2,w13,w32,w5,w0],[w1,w2,w13,w5,w46,w0],[w1,w2,w13,w5,w0,w24],[w1,w2,w13,w5,w0,w42],[w1,w2,w4,w32,w0,w42],[w1,w2,w4,w5,w0,w42],[w227,w81,w1,w2,w4,w5,w0],[w54,w1,w2,w4,0xff005500ff005500,w5,w0],[w54,w1,w2,w4,w5,w107,w0],[w54,w1,w2,w183,w5,w0],[w156,w1,w2,w4,w5,w0],[w86,w81,w1,w2,w4,w5,w0],[w86,w21,w1,w2,w4,w5,w0],[w86,w15,w1,w2,w4,w5,w0],[w218,w1,w2,w4,w5,w0],[w21,w58,w1,w2,w4,w5,w0],[w21,w1,w93,w4,w5,w0],[w21,w1,w73,w4,w5,w0],[w129,w15,w1,w2,w5,w0],[w185,w1,w2,w5,w0,w42],[0x2222000022220000,w15,w1,w2,w4,w5,w0],[w88,w1,w228,w4,w5,w0],[w88,w1,w4,w5,w0,w229],[w184,w15,w1,w2,w4,w5,w0],[w108,w1,w2,w4,w5,w0],[w56,w1,w2,w5,w0],[0x8888aaaa8888aaaa,w1,w2,w4,w5,w0],[w219,w1,w2,w4,w5,w0],[w92,w1,w2,w5,w0],[w35,w15,w1,w2,w4,w5,w0],[w58,w1,w2,w4,w5,w0],[w121,w1,w2,w4,w5,w0],[w15,w1,w2,0xeeeecccceeeecccc,w4,w5,w0],[w15,w1,w2,w4,w5,w97,w0],[w220,w1,w2,w4,w5,w0],[w89,w1,w2,w4,w5,w0],[w94,w1,w2,w4,w5,w0],[w94,w1,w2,w4,w5,w0,w42],[w1,w2,w130,w4,w5,w0],[w1,w2,w228,w4,w5,w0],[w1,w2,0xf0f0f000f0f0f000,w5,w0,w42],[w1,w2,w4,w5,w107,w0],[w1,w2,w4,w5,w221,w0],[w1,w2,w4,w5,w97,w0],[w1,w2,w4,w5,w128,w0],[w1,w2,w4,w5,w0,0xffff00aaffff00aa],[w1,w2,w4,w5,w0,w229],[w1,w2,w4,w5,w0,w138],[w1,w2,w4,w5,w0,w29],[w1,w106,w4,w5,w0],[w1,w73,w4,w5,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsI : Zr true ZU 6 ZgU := Zi (nl := 161) (nx := ZsG) (Zb ZdY 1780 [0x6c220e16d11e20ea,0xc22e02a0f1e06020,0x257e2f0f2cc7cbca,0x1e50e2720e50e43e,0xe7f0e3d7f47fc0e2,0x80d2e68851d1e644,0x2f0e8232642f76c8,0x6099d7d3e72262f5,0xe1224d66c272f22,0x1225e10224f2e212,0xb00432f7f34d20e,0x7227909d82f2334f,0xd08f332337f0b443,0xe5224e50e82e2527,0x54f044f18f02720,0x8d0200203e264f0,0xe6b8b0e228f3e2bd,0x332f32f30e92f331,0xc00231e20e6b220e,0xf0e01e6b1e8c38f8,0xe8c00ab0e040e074,0x4f58d0e06b6ba2f0,0xe5bbd08c5530fcb8,0x7f8c040e047f0e01,0x7721e03e5b220e05,0xe70e3dc3fd0e855,0xfb2f0e782281e3a2,0x17e0cd4e633d2fc2,0xe103e194f220d1,0x87004e920e81e3cd,0x5e6701100f55778,0x4e6071e07c0e4b2e,0xa4f110d3e07c0e0,0xe0e2f0e0220e4b2e,0x20e04dddcd004b60,0x5e61e358f348f300,0x3ac004e63371e3ac,0x3f2f0e30e2b30e23,0x39dc0f070f32b223,0x78f2b68f8b0d0f2b,0x2b2b1e3225e61e2b,0x703f6e623234b4e6,0x3f3bc4f3b13f4b4f,0xe733f61e0abbc442,0x88f8d0bc070f60f3,0x320e370e343f30e5,0xf53f0e731e704e63,0x383f666c5cc73f63,0xc0f80f3e73a3f93f,0xf06cbd4fc1f990e7,0x21e6bdccdd66c3b0,0x1e644f4f067f0e4f,0xb4bd0f90f7e60022,0xb2e31e7202000e64,0x4c4c7b7b1ed1f0e2,0xc7b4c98fd1f335e7,0x330e2b30e2b334c4,0x7d80f3b3f060f32b,0x5521e090f32b1e0,0x7c07c4e07e52e055,0x44113e405f18e400,0x130f7e11e01e19e0,0xd15f04000e21131f,0x25f0dd61f123e100,0x35f261f0257f2055,0xe53e32e2024e0122,0x33ac3ac2e02e5006,0x45f2e01e81f1e21f,0xf65f0e21f4455f3b,0x8f370f042e081f81,0xb4385f75f71f3a,0xf20e04e0b1e2cc0f,0xe03e2cb5fa5f0095,0xedb1ee1fd0f00e42,0xbdbc5fe1f0e44e01,0xb430e20edb42e0d,0xec441e04e0b1eec0,0x2e91f0e30e42e02e,0xe322370e3b8fae9,0x23e5d5f22eab1e2d,0x90e270e2392f23e5,0x41f076e05e9e5f4e,0xfbf5f5e40f0e3b00,0x43e02efb06f3b0e,0xe3bc3f3b16f60f1e,0xb3e50f26f50f50f1,0x4e0440e03e0cc8f3,0x8fd8f3e536f2e544,0xc041f0043b45eabe,0x346f0e700900bc7b,0x33f1f00b0b4710fa,0xb0b0b480fa56ff8f,0x61f526b0530f1bbb,0x51e866f522cc30f1,0xe94e09e9cc776f4e,0x3e07eeb022061e03,0x2286f90f1e03e0b4,0xe02e42e20e07e1c0,0x60e23e03e29e5221,0x204e296f041f01e2,0xb1e2d7eab0044f20,0x4c77f77f3ea1f7b7,0x6000f70e7b4c7b0e,0x2687f270e2790886,0x112e21272209f232,0xf21e1223e10287f0,0xe01e22e319f11242,0xf321e30e420e8c20,0xdc3fd2235e22e0c3,0x3ffc78b0f2b01885,0xf69cb29fc1f3e3fd,0x1e90e7be004f1df3,0xe09910f0e01e900,0x2002bb6fa6f7fc1,0xb1be3f53fb2f03f7,0xb00221e4b0e0b6f1,0xfd2f43f4b23f39f2,0x204bf4f1e2b62f73,0xe2ba6f9b9bd3f20,0x13f049f0e0a0f1e0,0xe4f0052f63fc2f00,0x1f130f0e100a0f00,0xfc6f0400416d0e13,0x83f66f16d3e10f3,0x6f276f020e52259f,0xf69f2e2024e0522d,0x332e1b00bcb31b79,0x3b3c3e39e3c31b1b,0x3be0f8e1b3e30e1b,0x1b3e33b3b2ee0f3b,0xe530fcb99f53389f,0xe31e7a3f04f005b0,0x10e04e67e044a9f2,0xfd9fbbc9fb9fbb3e,0xfbb01fe10aff9fe9,0x5fbb26fbb65fbbf5,0xb3333fa2f36fe5fc,0xdbdb0e33e28e01ed,0xedc0e80e20e322,0x33e8331e82271f8e,0x1af04e4f2f002cdc,0xe101105f09e102af,0xf025f05e41e131f2,0x7fc3e6f09710f7e2,0x53e62004af0443af,0xffd0e7b4f2e60e95,0x8e01efb33a4f66c1,0xeb330efb5af22f1f,0x30eeb56f1e006feb,0x43cbb3f00eb36af3,0x1de6fc6f530f100b,0x40e85593f30f5b5b,0x56b6b5e01e5b2e04,0xb7b54f1e05b24e85,0xb5e01e1c0e31e0c7,0xb330c0c331e0c0ec,0xe201c3cb1e07b7,0xe70e5007af1e520,0x2200f2e5d5f25500,0x288505f0f96f35f5,0x171f32bf0fd6f51e,0xe382f85f055f18af,0xf3e04e4b1e32b2b2,0xef6fbe9c1e0b5fa5,0x5bb3c3e33ebb1e30,0x70e260e21e03e29e,0x34349af434f37f7e,0xe91e224f2e63aaf,0xe894f1e988438e83,0xf5e53430e5d7e574,0xb0f46f1d715f50ba,0x1f016f391f6b6b55,0x86f6e01b1bcaf1f,0xc2231e24227e6b6e,0x3e820e8424225c25,0xb37e232237e3d255,0x220f7b7b5c25c7b7,0x327b7bdaf23e320f,0x17b7beaf275f045f,0xe0120e3b95f24e3b,0x3e27e50e7b3e4c25,0xaf00e23e322e03e5,0xd2284f5e074f2e0f,0x64f6e047fde0ada,0xbd4f5e0c4f2e00bf,0xe067fde09b9b72f9,5]) Zcg ZsF ZsH rfl (by decide +kernel)
def ZsJ := Zf ZgU
set_option maxRecDepth 16384 in
lemma ZsK : 107 = ZgU.length := rfl
set_option maxRecDepth 16384 in
def ZgV : List (List Nat) := [[w54,w1,w2,w4,w5,w0],[w71,w1,w2,w4,w5,w0],[w81,w1,w2,w4,w5,w0],[w21,w1,w2,w4,w5,w0],[w120,w1,w2,w5,w0],[w70,w1,w2,w5,w0],[w88,w1,w2,w4,w5,w0],[w88,w1,w4,w5,w0],[w53,w1,w2,w4,w5,w0],[w122,w1,w2,w4,w5,w0],[w27,w1,w4,w5,w0],[w44,w1,w2,w5,w0],[w6,w1,w2,w4,w5,w0],[w15,w1,w2,w4,w5,w0],[w1,w2,w13,w5,w0],[w1,w2,w4,w32,w5,w0],[w1,w2,w4,w5,w46,w0],[w1,w2,w4,w5,w0,w24],[w1,w2,w4,w5,w0,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsL : Zr true ZU 7 ZgV := Zi (nl := 107) (nx := ZsJ) (Zb ZdY 624 [0xf0e142323242a6ca,0x285f64f323e144e4,0x6e16c02fe13f4fbc,0x9d1d6e11e24d27d2,0xe6b0e00dfc26d2,0x2e042e095f2e074f,0xe0bd063f2e012e04,0xe05b5b22fd5e0cd2,0xdcdc0e38d7e000fd,0x8cc66f8e1dcdc1e3,0x3aea75f8bc54f96f,0xe12e0dc3dc1e3ae1,0xd10f3d0fc0f370f2,0xb06f24f1e7ccc6fd,0xf2b0046f015f02b2,0xfac7c661e0664494,0x6f0f00b0f2b0e063,0xf761f0760f00a0f6,0xdfc771f41f0dd10,0x2b90f00f1f2e066,0x80f06031f62e02b,0x11e49e18d00ac7c0,0x2e460f062f05e4ce,0x10142f1e417e4d5f,0xf05e411d152f070f,0x8e37e11e8b80f082,0xfe12e8ba6f0e3b5f,0x38b8b338b8b6e308,0x6e00e8b1e342e12e,0x342f05fe165f334f,0xf30e2c0e3f0f372f,0xe4b6f0e3a5fee036,0x4d8c3f5e0a2f0e01,0x6e0f3f4e4be32c2c,0xe026f30edb0e390f,0xe004f0e3b2e8b03f,0x3e4ce3ecec22e3f5,0x6e42e18b8b5e0d3f,0xfbdd2fb2f404fe1,0xf483f4beaf5fde1b,0x33fc2f04f4a3f4a2,0x86f04fe0a33a0fcd,0x5e10e3deae5f0e3,0xba6ca61f3e01e1ae,0x1cbcb305f316fcbc,0x45f3b4f114476f4e,0x5fea3c5fcca4f84f,0xc3fcb03fcb3e16c0,0x52f6e1e3fcb23fcb,0x1f41ffde2f13ff2f,0xf4f3f453f408fe17,0x73f43f43e1d3f4b3,0xc2f2e0b2f031f00f,0xf0c0f3e035f014e0,0x43f10fe0999d9f2,0x1e41e093f00c1f6e,0x12e355f6e083f0e0,0xe4de0ebeb7dfb03f,0x4f3f1f9e053fbe01,0xf0e01e43344f0e3d,0xc4f30c2223f5e0a3,0x6e01e4ae01c1c2e3,0x244ae35e414e0b3f,0xf0033f5572f00d2f,0x2e2f13f0d0f50562,0x5bc25525fe6f56d2,0x2d2d0042e24e00e,0x6f5582f02273f53e,0x3f004d6f00550015,0xe0acc1f7cac7c009,0]) Zcg ZsI ZsK rfl (by decide +kernel)
def ZsM := Zf ZgV
set_option maxRecDepth 16384 in
lemma ZsN : 19 = ZgV.length := rfl
set_option maxRecDepth 16384 in
def ZgW : List (List Nat) := [[w1,w2,w4,w5,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsO : Zr true ZU 8 ZgW := Zi (nl := 19) (nx := ZsM) (Zb ZdY 44 [0xc116d111dfca7d8b,0x116cabdaaca8d5cc,0xb10f8b4d8b00f1e4,0xd5c20f5c20f5c9d8,0xcddfd0d20f5c20fc,3015]) Zcg ZsL ZsN rfl (by decide +kernel)
def ZBA := Zf ZgW
set_option maxRecDepth 16384 in
lemma ZBB : 1 = ZgW.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zre : ZN true Zae ZU 9 := Zs Zah ZsO (by decide +kernel)

def stop_T : Nat := 508887990328557738
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,32,34),(2,48,52),(3,1,9),(4,0,16),(5,2,34)]
set_option maxHeartbeats 0 in
lemma stop_B : Zv stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma stop_s_0 : Zc true stop_R stop_T (18374966859414961920,9,[5,1,2,0,4],false) := Zk (w := 8) stop_B Zah Zre (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_Z : List ZB := [(18374966859414961920,9,[5,1,2,0,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_Z_ok : ∀ p ∈ stop_Z, Zc true stop_R stop_T p := by
  intro p hp
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact stop_s_0
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def stop_t : ZH := (stop_C.map (ZK true stop_Z),[],[[]],[1,3,5,7,16,17,18,19,20,21,22,23,24,26,28,30,33,34,35,37,38,39,41,42,43,45,46,47,48,49,50,51,56,57,58],[0,2,4,6,8,9,10,11,12,13,14,15,25,27,29,31,32,36,40,44,52,53,54,55,59,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_tp : ZE true stop_R stop_T stop_t := Zy (Zt stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,8,32,128,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,67108864,268435456,1073741824,8589934592,17179869184,34359738368,137438953472,274877906944,549755813888,2199023255552,4398046511104,8796093022208,35184372088832,70368744177664,140737488355328,281474976710656,562949953421312,1125899906842624,2251799813685248,72057594037927936,144115188075855872,288230376151711744]
def stop_QM : List Nat := [1,4,16,64,256,512,1024,2048,4096,8192,16384,32768,33554432,134217728,536870912,2147483648,4294967296,68719476736,1099511627776,17592186044416,4503599627370496,9007199254740992,18014398509481984,36028797018963968,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := Zf stop_t.cuts
def stop_K16 := Zf (stop_t.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_cfg : ZD true stop_R stop_T stop_E stop_t 1 1 536870911 35 29 536870912 (ofL [288230376688582657,72057594172145664,18014398543036416,4503599635759104,1125899908939776,281474977234944,70368744308736,17592186077184,4398046519296,1099511629824,274877907456,68719476864,17179869216,4294967304,576460753377165314,144115188344291328,67108864]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,36028797018963967]) stop_PM stop_QM stop_C16 stop_K16 := Zu stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def stop_d_9 : List (List Nat) := [[w1,w2,w4,w5,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_l_9 : Zr true stop_T 9 stop_d_9 := Zi (nl := 0) (nx := []) (Zb stop_P 2 [208864]) stop_cfg (Zq true stop_T 8) rfl rfl (by decide +kernel)
def stop_x_9 := Zf stop_d_9
set_option maxRecDepth 16384 in
lemma stop_n_9 : 1 = stop_d_9.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_L : ZN true stop_R stop_T 10 := Zs stop_B stop_l_9 (by decide +kernel)

def ZbO : Nat := 9150891124380827390
def Zda : List Nat := [0,1,2,3]
def Zrf : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,7,15)]
set_option maxHeartbeats 0 in
lemma Zdb : Zv ZbO Zda Zrf = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZsP : Zc true Zda ZbO (65280,5,[0,1,2],false) := Zk (w := 8) Zdb ZdB ZjX (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlr : List ZB := [(65280,5,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpU : ∀ p ∈ Zlr, Zc true Zda ZbO p := by
  intro p hp
  simp only [Zlr, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZsP
set_option maxRecDepth 16384 in
def ZAc : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiP : ZH := (ZAc.map (ZK true Zlr),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,14],[0,8,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxZ : ZE true Zda ZbO ZiP := Zy (Zt ZpU (by decide +kernel)) (by decide +kernel)
def Zya : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192,16384]
def Zyb : List Nat := [1,256,32768]
def ZsQ := Zf ZiP.cuts
def ZsR := Zf (ZiP.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsS : ZD true Zda ZbO Zrf ZiP 1 1 7 13 3 8 78536544841 549755813887 Zya Zyb ZsQ ZsR := Zu Zdb ZxZ (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAd : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgX : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsT : Zr true ZbO 5 ZgX := Zi (nl := 0) (nx := []) (Zb ZAd 2 [53216]) ZsS (Zq true ZbO 4) rfl rfl (by decide +kernel)
def ZBC := Zf ZgX
set_option maxRecDepth 16384 in
lemma ZBD : 1 = ZgX.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zls : ZN true Zda ZbO 6 := Zs Zdb ZsT (by decide +kernel)

def ZbP : Nat := 12465028069888666876
def Zdc : List Nat := [0,1,2,3]
def Zrg : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
lemma ZiQ : Zv ZbP Zdc Zrg = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZsU : Zc true Zdc ZbP (65280,3,[0,1,2],false) := Zk (w := 8) ZiQ Zbg ZbM (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlt : List ZB := [(65280,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpV : ∀ p ∈ Zlt, Zc true Zdc ZbP p := by
  intro p hp
  simp only [Zlt, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZsU
set_option maxRecDepth 16384 in
def ZAe : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiR : ZH := (ZAe.map (ZK true Zlt),[],[[]],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyc : ZE true Zdc ZbP ZiR := Zy (Zt ZpV (by decide +kernel)) (by decide +kernel)
def Zyd : List Nat := [4,8,16,32,64,128,1024,2048,8192,32768]
def Zye : List Nat := [1,2,256,512,4096,16384]
def ZsV := Zf ZiR.cuts
def ZsW := Zf (ZiR.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsX : ZD true Zdc ZbP Zrg ZiR 1 1 63 10 6 64 18300341342965825 1152921504606846975 Zyd Zye ZsV ZsW := Zu ZiQ Zyc (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAf : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgY : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsY : Zr true ZbP 3 ZgY := Zi (nl := 0) (nx := []) (Zb ZAf 1 [0]) ZsX (Zq true ZbP 2) rfl rfl (by decide +kernel)
def ZBE := Zf ZgY
set_option maxRecDepth 16384 in
lemma ZBF : 1 = ZgY.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAg : ZN true Zdc ZbP 4 := Zs ZiQ ZsY (by decide +kernel)

def Zcx : Nat := 12172289627275438316
def ZdZ : List Nat := [0,1,2,3]
def Zrh : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
lemma Zdd : Zv Zcx ZdZ Zrh = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zri : List ZB := []
lemma ZpW : ∀ p ∈ Zri, Zc true ZdZ Zcx p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZAh : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZiS : ZH := (ZAh.map (ZK true Zri),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyf : ZE true ZdZ Zcx ZiS := Zy (Zt ZpW (by decide +kernel)) (by decide +kernel)
def Zyg : List Nat := [4,8,32,64,128,2048,8192,32768]
def Zyh : List Nat := [1,2,16,256,512,1024,4096,16384]
def ZsZ := Zf ZiS.cuts
def Zta := Zf (ZiS.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztb : ZD true ZdZ Zcx Zrh ZiS 0 0 255 8 8 256 72340172838076673 18446744073709551615 Zyg Zyh ZsZ Zta := Zu Zdd Zyf (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAi : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgZ : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztc : Zr true Zcx 3 ZgZ := Zi (nl := 0) (nx := []) (Zb ZAi 0 []) Ztb (Zq true Zcx 2) rfl rfl (by decide +kernel)
def ZBG := Zf ZgZ
set_option maxRecDepth 16384 in
lemma ZBH : 1 = ZgZ.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZiT : ZN true ZdZ Zcx 4 := Zs Zdd Ztc (by decide +kernel)

def Zbh : Nat := 3386195639074172670
def Zcy : List Nat := [0,1,2,3]
def Zrj : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
lemma Zcz : Zv Zbh Zcy Zrj = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Ztd : Zc true Zcy Zbh (21845,3,[1,2,3],false) := Zk (w := 0) Zcz Zak Zan (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zte : Zc true Zcy Zbh (65280,3,[0,1,2],false) := Zk (w := 8) Zcz Zak Zan (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlu : List ZB := [(21845,3,[1,2,3],false),(65280,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpX : ∀ p ∈ Zlu, Zc true Zcy Zbh p := by
  intro p hp
  simp only [Zlu, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact Ztd
  · exact Zte
set_option maxRecDepth 16384 in
def ZAj : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
set_option maxRecDepth 16384 in
def ZiU : ZH := (ZAj.map (ZK true Zlu),[],[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyi : ZE true Zcy Zbh ZiU := Zy (Zt ZpX (by decide +kernel)) (by decide +kernel)
def Zyj : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192]
def Zyk : List Nat := [1,256,4096,16384,32768]
def Ztf := Zf ZiU.cuts
def Ztg := Zf (ZiU.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZkL : ZD true Zcy Zbh Zrj ZiU 2 2 31 11 5 32 1162219258676257 36028797018963967 Zyj Zyk Ztf Ztg := Zu Zcz Zyi (by decide +kernel)
set_option maxRecDepth 16384 in
def Zrk : List (List Nat) := [[3,0,2,1]]
set_option maxRecDepth 16384 in
def Zha : List (List Nat) := [[w1,w2,w186,w4],[w2,w33,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zth : Zr true Zbh 3 Zha := Zi (nl := 0) (nx := []) (Zb Zrk 0 []) ZkL (Zq true Zbh 2) rfl rfl (by decide +kernel)
def Zti := Zf Zha
set_option maxRecDepth 16384 in
lemma Ztj : 2 = Zha.length := rfl
set_option maxRecDepth 16384 in
def Zhb : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztk : Zr true Zbh 4 Zhb := Zi (nl := 2) (nx := Zti) (Zb Zrk 4 [12816]) ZkL Zth Ztj rfl (by decide +kernel)
def ZBI := Zf Zhb
set_option maxRecDepth 16384 in
lemma ZBJ : 1 = Zhb.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zlv : ZN true Zcy Zbh 5 := Zs Zcz Ztk (by decide +kernel)

def Zal : Nat := 3093128433894227948
def ZaM : List Nat := [0,1,2,3,4]
def Zrl : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
lemma Zbi : Zv Zal ZaM Zrl = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Ztl : Zc true ZaM Zal (4294901760,6,[0,1,2,3],false) := Zk (w := 16) Zbi ZjY ZwE (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztm : Zc true ZaM Zal (2863311530,6,[1,2,3,4],false) := Zk (w := 1) Zbi Zdb Zls (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztn : Zc true ZaM Zal (252645135,4,[0,1,3,4],false) := Zk (w := 0) Zbi ZiQ ZAg (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zto : Zc true ZaM Zal (84215045,3,[1,3,4],false) := Zk (w := 0) Zbi Zak Zan (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztp : Zc true ZaM Zal (1347440720,3,[1,3,4],false) := Zk (w := 4) Zbi Zak Zan (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztq : Zc true ZaM Zal (858993459,4,[0,3,2,4],false) := Zk (w := 0) Zbi Zdd ZiT (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztr : Zc true ZaM Zal (4042322160,5,[0,1,3,4],false) := Zk (w := 4) Zbi Zcz Zlv (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlw : List ZB := [(4294901760,6,[0,1,2,3],false),(2863311530,6,[1,2,3,4],false),(252645135,4,[0,1,3,4],false),(84215045,3,[1,3,4],false),(1347440720,3,[1,3,4],false),(858993459,4,[0,3,2,4],false),(4042322160,5,[0,1,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpY : ∀ p ∈ Zlw, Zc true ZaM Zal p := by
  intro p hp
  simp only [Zlw, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Ztl
  · exact Ztm
  · exact Ztn
  · exact Zto
  · exact Ztp
  · exact Ztq
  · exact Ztr
set_option maxRecDepth 16384 in
def ZAk : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(0,[]),(1,[]),(1,[(0,0,1)]),(2,[]),(0,[(0,1,2),(2,0,4)]),(3,[]),(4,[]),(5,[]),(0,[(3,1,2)]),(0,[(0,1,2)]),(6,[]),(1,[(0,2,3)]),(0,[(3,1,2),(1,3,4)]),(0,[(3,1,2),(2,3,4)]),(1,[(0,0,2)]),(0,[(3,1,3)]),(0,[(0,1,3)]),(1,[(1,0,2)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(1,[(0,2,3),(1,0,2)]),(1,[(1,0,2),(0,3,4)]),(0,[(2,1,3),(2,0,4)]),(0,[(2,1,3),(2,2,4)]),(1,[(2,0,2),(2,3,4)]),(1,[(2,0,2)]),(6,[(0,2,3)]),(0,[(3,1,3),(2,2,4)]),(1,[(3,0,2)]),(1,[(3,0,2),(0,2,3)]),(0,[(0,2,3)]),(0,[(2,2,3)]),(0,[(1,2,3)]),(0,[(3,2,3)])]
set_option maxRecDepth 16384 in
def ZiV : ZH := (ZAk.map (ZK true Zlw),[],[[]],[2,3,5,6,7,8,9,10,11,12,13,14,15,18,19,21,22,23,25,27,29],[0,1,4,16,17,20,24,26,28,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyl : ZE true ZaM Zal ZiV := Zy (Zt ZpY (by decide +kernel)) (by decide +kernel)
def Zym : List Nat := [4,8,32,64,128,256,512,1024,2048,4096,8192,16384,32768,262144,524288,2097152,4194304,8388608,33554432,134217728,536870912]
def Zyn : List Nat := [1,2,16,65536,131072,1048576,16777216,67108864,268435456,1073741824,2147483648]
def Zts := Zf ZiV.cuts
def Ztt := Zf (ZiV.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zch : ZD true ZaM Zal Zrl ZiV 35 35 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) Zym Zyn Zts Ztt := Zu Zbi Zyl (by decide +kernel)
set_option maxRecDepth 16384 in
def Zea : List (List Nat) := [[4,6,8,19,11,1,12,7,2,35,16,20,27,36,26,32],[37,38,18,0,9,39,17,29,15,40,41,42,43,3,10,31],[48,50,46,45,47,49,21,44,53,51,54,52,30,55,56,58],[57,59,25,60,22,33,5,23,28,14,34,24,13,64,69,61],[67,68,62,70,65,66,63,72,71]]
set_option maxRecDepth 16384 in
def Zhc : List (List Nat) := [[w1,w123,w32,w46],[w137,w4,w32,w46],[0x33ccffcc33ccffcc,w1,w4,w32],[w1,w230,w32,w46]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztu : Zr true Zal 3 Zhc := Zi (nl := 0) (nx := []) (Zb Zea 0 []) Zch (Zq true Zal 2) rfl rfl (by decide +kernel)
def Ztv := Zf Zhc
set_option maxRecDepth 16384 in
lemma Ztw : 4 = Zhc.length := rfl
set_option maxRecDepth 16384 in
def Zhd : List (List Nat) := [[w53,w1,w4,w32,w46],[w105,w1,w4,w32,w46],[w1,w77,w4,w32,w46],[w1,w123,w5,w46,w0],[w1,w157,w4,w32,w46],[w139,w1,w123,w5,w0],[w231,w53,w1,w4,w32],[w137,w2,w4,w32,w5],[w137,w4,w5,w46,w0],[w232,w1,w4,w32,w46],[w53,w1,w123,w2,w32],[w53,w1,w2,w233,w32],[w53,w1,w4,w32,w187],[0x33cc33cc33cc33cc,w1,w4,w5,w0],[w234,w1,w2,w4,w32],[w235,w2,w4,w32,w5],[w1,w123,w2,w32,w5],[w1,w236,w4,w32,w46],[w1,w2,w237,w32,w5],[w1,w2,w4,w32,w124],[0xccffcc00ccffcc,w1,w2,w4,w46],[0xaa222222aa222222,w2,w4,w32,w5],[w1,w230,w2,w32,w5],[w1,w2,0xf0303030f0303030,w32,w5],[w1,w2,w4,w5,0xff300000ff300000],[w1,w2,w4,w5,0xffc00000ffc00000]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztx : Zr true Zal 4 Zhd := Zi (nl := 4) (nx := Ztv) (Zb Zea 12 [0xb9956b2b2b5b92b9,1717]) Zch Ztu Ztw rfl (by decide +kernel)
def Zty := Zf Zhd
set_option maxRecDepth 16384 in
lemma Ztz : 26 = Zhd.length := rfl
set_option maxRecDepth 16384 in
def Zhe : List (List Nat) := [[w53,w1,w4,w5,w46,w0],[w139,w105,w1,w4,w5,w0],[w139,w53,w1,w4,w5,w0],[w139,w1,w2,w4,w32,w5],[w140,w1,w2,w4,w32,w5],[w105,w1,w2,w4,w32,w5],[w105,w1,w4,w5,w46,w0],[w53,w1,w2,w4,w32],[w53,w1,w2,w4,w32,w5],[w1,w77,w2,w4,w32,w5],[w1,w77,w4,w5,w46,w0],[w1,w157,w2,w4,w32,w5],[w1,w157,w4,w5,w46,w0],[w1,w2,w186,w4,w32,w5],[w1,w2,w4,w32,w5,w46],[w1,w2,w4,w32,w46],[w231,w1,w2,w4,w32,w5],[0xf0f0f000f0f0f0,w1,w2,w4,w32,w5],[w137,w2,w4,w5,w0],[w232,w1,w2,w4,w32,w5],[w53,w1,w123,w2,w5,w0],[w53,w1,w2,w233,w5,w0],[w234,w1,w2,w4,w5,w0],[w235,w2,w4,w5,w0],[w1,w123,w2,w5,w0],[w1,w236,w2,w4,w32,w5],[w1,w2,0xccfcccfcccfcccfc,w4,w5,w0],[w1,w2,0xcf00cf00cf00cf00,w4,w5,w0],[w1,w2,0xf0000000f0000000,w4,w32,w5],[w1,w2,w237,w5,w0],[w1,w2,w4,0xfcccfcccfcccfccc,w5,w0],[w1,w2,w4,w32,w5,w187],[w1,w2,w4,w5,0xff0f0000ff0f0000],[w1,w2,w4,w5,0xff30ff30ff30ff30,w0],[w1,w2,w4,w5,0xff330000ff330000],[w1,w2,w4,w5,w124,w0],[w1,w2,w4,w5,w128],[w1,w2,w4,w5,w128,w46]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtA : Zr true Zal 5 Zhe := Zi (nl := 26) (nx := Zty) (Zb Zea 129 [0xdc1b6c6eb5c7956b,0x58c7c392b72bad33,0xc69ec1bfb9c1d1d5,0x5caba5b1c5bacfc0,0xd2b5b1ebc0b9abab,0x4d1b3d62d0b9acc0,0xd0c0721c02e7fb33,0xc08c6b7ccbb5d1bb,0xb6b11cd6c11ac077,0x11fded700daddece,0x875511339c00fdc,0x8b8b227d7d56d10f,0x338b8b9d9d58dfc]) Zch Ztx Ztz rfl (by decide +kernel)
def ZtB := Zf Zhe
set_option maxRecDepth 16384 in
lemma ZtC : 38 = Zhe.length := rfl
set_option maxRecDepth 16384 in
def Zhf : List (List Nat) := [[w139,w1,w2,w4,w5,w0],[w140,w1,w2,w4,w5,w0],[w105,w1,w2,w4,w5,w0],[w53,w1,w2,w4,w5,w0],[w1,w77,w2,w4,w5,w0],[w1,w157,w2,w4,w5,w0],[w1,w2,w186,w4,w5,w0],[w1,w2,w4,w32,w5],[w1,w2,w4,w5,w46,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtD : Zr true Zal 6 Zhf := Zi (nl := 38) (nx := ZtB) (Zb Zea 213 [0x20e41e24d722e3b,0xb30f0b22e0b3220f,0xb0b0b5b0e22b21e3,0xb70e02040f2e10b6,0xe040e150f4b02e4,0xe072e14bab4b4b4,0x441e11e9b70f060f,0xcb9beb9b9b402bfb,0x26d02d0e43d0391e,0xa1c5b292cbcb1ea2,0x221e1dc02e2caa0c,0xe41e3c5d080f00,0xe23edb3ccc0428c,0x7c229c21ebba2077,0xc71e040290f4e1bb,0xfe64c5c00441e4,0xceca0f8deb1b1bcc,0xb0f0c1c6b6cac7cf,0x8b1bab1b5c1b0d1b,0xa929c2fb8c5e7b0e,0x336c3ac227070339,0x2e3d0f3c0f]) Zch ZtA ZtC rfl (by decide +kernel)
def ZtE := Zf Zhf
set_option maxRecDepth 16384 in
lemma ZtF : 9 = Zhf.length := rfl
set_option maxRecDepth 16384 in
def Zhg : List (List Nat) := [[w1,w2,w4,w5,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtG : Zr true Zal 7 Zhg := Zi (nl := 9) (nx := ZtE) (Zb Zea 21 [0x91ceb5b44ab00fe8,0xc2e542b4fb1e56b,485]) Zch ZtD ZtF rfl (by decide +kernel)
def ZBK := Zf Zhg
set_option maxRecDepth 16384 in
lemma ZBL : 1 = Zhg.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAl : ZN true ZaM Zal 8 := Zs Zbi ZtG (by decide +kernel)

def ZbQ : Nat := 550010496986777506
def Zde : List Nat := [0,1,2,3]
def Zrm : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8)]
set_option maxHeartbeats 0 in
lemma Zdf : Zv ZbQ Zde Zrm = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZtH : Zc true Zde ZbQ (52428,5,[0,2,3],false) := Zk (w := 2) Zdf ZgF Zlf (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlx : List ZB := [(52428,5,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpZ : ∀ p ∈ Zlx, Zc true Zde ZbQ p := by
  intro p hp
  simp only [Zlx, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZtH
set_option maxRecDepth 16384 in
def ZAm : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiW : ZH := (ZAm.map (ZK true Zlx),[],[[]],[1,5,7,8,9,10],[0,2,3,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyo : ZE true Zde ZbQ ZiW := Zy (Zt ZpZ (by decide +kernel)) (by decide +kernel)
def Zyp : List Nat := [2,32,128,256,512,1024]
def Zyq : List Nat := [1,4,8,16,64,2048,4096,8192,16384,32768]
def ZtI := Zf ZiW.cuts
def ZtJ := Zf (ZiW.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtK : ZD true Zde ZbQ Zrm ZiW 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 Zyp Zyq ZtI ZtJ := Zu Zdf Zyo (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAn : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhh : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtL : Zr true ZbQ 5 Zhh := Zi (nl := 0) (nx := []) (Zb ZAn 2 [45024]) ZtK (Zq true ZbQ 4) rfl rfl (by decide +kernel)
def ZBM := Zf Zhh
set_option maxRecDepth 16384 in
lemma ZBN : 1 = Zhh.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zly : ZN true Zde ZbQ 6 := Zs Zdf ZtL (by decide +kernel)

def ZbR : Nat := 4485090715960753726
def Zdg : List Nat := [0,1,2]
def Zrn : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
lemma ZcA : Zv ZbR Zdg Zrn = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZtM : Zc true Zdg ZbR (85,3,[1,2],false) := Zk (w := 0) ZcA ZcR ZgJ (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlz : List ZB := [(85,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqa : ∀ p ∈ Zlz, Zc true Zdg ZbR p := by
  intro p hp
  simp only [Zlz, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZtM
set_option maxRecDepth 16384 in
def ZAo : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiX : ZH := (ZAo.map (ZK true Zlz),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyr : ZE true Zdg ZbR ZiX := Zy (Zt Zqa (by decide +kernel)) (by decide +kernel)
def Zys : List Nat := [2,4,8,16,32]
def Zyt : List Nat := [1,64,128]
def ZtN := Zf ZiX.cuts
def ZtO := Zf (ZiX.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtP : ZD true Zdg ZbR Zrn ZiX 1 1 7 5 3 8 4681 32767 Zys Zyt ZtN ZtO := Zu ZcA Zyr (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAp : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhi : List (List Nat) := [[w1,w2,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtQ : Zr true ZbR 3 Zhi := Zi (nl := 0) (nx := []) (Zb ZAp 2 [480]) ZtP (Zq true ZbR 2) rfl rfl (by decide +kernel)
def ZBO := Zf Zhi
set_option maxRecDepth 16384 in
lemma ZBP : 1 = Zhi.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZiY : ZN true Zdg ZbR 4 := Zs ZcA ZtQ (by decide +kernel)

def ZaN : Nat := 572528838726256626
def Zbx : List Nat := [0,1,2,3]
def Zro : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
lemma Zby : Zv ZaN Zbx Zro = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZtR : Zc true Zbx ZaN (13107,4,[0,2,3],false) := Zk (w := 0) Zby ZcA ZiY (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtS : Zc true Zbx ZaN (52428,4,[2,0,3],false) := Zk (w := 2) Zby ZdX Zrc (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtT : Zc true Zbx ZaN (3855,3,[3,0,1],false) := Zk (w := 0) Zby Zak Zan (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtU : Zc true Zbx ZaN (4369,3,[2,3],false) := Zk (w := 0) Zby ZcR ZgJ (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZlA : List ZB := [(13107,4,[0,2,3],false),(52428,4,[2,0,3],false),(3855,3,[3,0,1],false),(4369,3,[2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqb : ∀ p ∈ ZlA, Zc true Zbx ZaN p := by
  intro p hp
  simp only [ZlA, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ZtR
  · exact ZtS
  · exact ZtT
  · exact ZtU
set_option maxRecDepth 16384 in
def ZAq : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(0,[(1,0,1)]),(1,[]),(2,[]),(3,[]),(1,[(1,0,1)])]
set_option maxRecDepth 16384 in
def ZiZ : ZH := (ZAq.map (ZK true ZlA),[],[[]],[1,4,5,6,7,8,9,10],[0,2,3,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyu : ZE true Zbx ZaN ZiZ := Zy (Zt Zqb (by decide +kernel)) (by decide +kernel)
def Zyv : List Nat := [2,16,32,64,128,256,512,1024]
def Zyw : List Nat := [1,4,8,2048,4096,8192,16384,32768]
def ZtV := Zf ZiZ.cuts
def ZtW := Zf (ZiZ.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZkM : ZD true Zbx ZaN Zro ZiZ 6 6 255 8 8 256 72340172838076673 18446744073709551615 Zyv Zyw ZtV ZtW := Zu Zby Zyu (by decide +kernel)
set_option maxRecDepth 16384 in
def Zrp : List (List Nat) := [[4,0,3,2,1,5,8,7,6]]
set_option maxRecDepth 16384 in
def Zhj : List (List Nat) := [[0xf000f000f000f00,w1,w2,w4,w5],[w1,w2,w4,w5,0xfff0fff0fff0fff0],[w2,w4,w155,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtX : Zr true ZaN 4 Zhj := Zi (nl := 0) (nx := []) (Zb Zrp 6 [21538]) ZkM (Zq true ZaN 3) rfl rfl (by decide +kernel)
def ZtY := Zf Zhj
set_option maxRecDepth 16384 in
lemma ZtZ : 3 = Zhj.length := rfl
set_option maxRecDepth 16384 in
def Zhk : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zua : Zr true ZaN 5 Zhk := Zi (nl := 3) (nx := ZtY) (Zb Zrp 13 [0x82723e1336e065e0]) ZkM ZtX ZtZ rfl (by decide +kernel)
def ZBQ := Zf Zhk
set_option maxRecDepth 16384 in
lemma ZBR : 1 = Zhk.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZlB : ZN true Zbx ZaN 6 := Zs Zby Zua (by decide +kernel)

def ZbS : Nat := 1079191527864536826
def Zdh : List Nat := [0,1,2,3]
def Zrq : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
lemma Zeb : Zv ZbS Zdh Zrq = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zub : Zc true Zdh ZbS (52428,4,[0,2,3],false) := Zk (w := 2) Zeb ZcA ZiY (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZlC : List ZB := [(52428,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqc : ∀ p ∈ ZlC, Zc true Zdh ZbS p := by
  intro p hp
  simp only [ZlC, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zub
set_option maxRecDepth 16384 in
def ZAr : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zja : ZH := (ZAr.map (ZK true ZlC),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyx : ZE true Zdh ZbS Zja := Zy (Zt Zqc (by decide +kernel)) (by decide +kernel)
def Zyy : List Nat := [2,8,16,32,64,128,512,1024,2048]
def Zyz : List Nat := [1,4,256,4096,8192,16384,32768]
def Zuc := Zf Zja.cuts
def Zud := Zf (Zja.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zue : ZD true Zdh ZbS Zrq Zja 1 1 127 9 7 128 72624976668147841 9223372036854775807 Zyy Zyz Zuc Zud := Zu Zeb Zyx (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAs : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhl : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuf : Zr true ZbS 4 Zhl := Zi (nl := 0) (nx := []) (Zb ZAs 2 [1504]) Zue (Zq true ZbS 3) rfl rfl (by decide +kernel)
def ZBS := Zf Zhl
set_option maxRecDepth 16384 in
lemma ZBT : 1 = Zhl.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrr : ZN true Zdh ZbS 5 := Zs Zeb Zuf (by decide +kernel)

def Zab : Nat := 17994658843979276
def Zar : List Nat := [0,1,2,3,4]
def Zrs : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,2,6),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
lemma ZaH : Zv Zab Zar Zrs = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zug : Zc true Zar Zab (4042322160,6,[0,3,1,4],false) := Zk (w := 4) ZaH Zkj Zxk (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zuh : Zc true Zar Zab (1431655765,6,[1,2,3,4],false) := Zk (w := 0) ZaH Zdf Zly (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zui : Zc true Zar Zab (2863311530,6,[1,2,3,4],false) := Zk (w := 1) ZaH Zby ZlB (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zuj : Zc true Zar Zab (252645135,5,[1,0,4,3],false) := Zk (w := 0) ZaH Zeb Zrr (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zuk : Zc true Zar Zab (50529027,4,[0,4,3],false) := Zk (w := 0) ZaH ZgL ZpI (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zul : Zc true Zar Zab (1145324612,3,[4,2,3],true) := Zk (w := 2) ZaH Zbg ZbM (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zum : Zc true Zar Zab (2290649224,3,[4,2,3],true) := Zk (w := 3) ZaH Zbg ZbM (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zun : Zc true Zar Zab (65535,4,[3,1,0,2],false) := Zk (w := 0) ZaH Zdd ZiT (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zuo : Zc true Zar Zab (5570645,3,[4,1,2],false) := Zk (w := 0) ZaH Zak Zan (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zup : Zc true Zar Zab (11141290,3,[4,1,2],false) := Zk (w := 1) ZaH Zak Zan (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZlD : List ZB := [(4042322160,6,[0,3,1,4],false),(1431655765,6,[1,2,3,4],false),(2863311530,6,[1,2,3,4],false),(252645135,5,[1,0,4,3],false),(50529027,4,[0,4,3],false),(1145324612,3,[4,2,3],true),(2290649224,3,[4,2,3],true),(65535,4,[3,1,0,2],false),(5570645,3,[4,1,2],false),(11141290,3,[4,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqd : ∀ p ∈ ZlD, Zc true Zar Zab p := by
  intro p hp
  simp only [ZlD, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Zug
  · exact Zuh
  · exact Zui
  · exact Zuj
  · exact Zuk
  · exact Zul
  · exact Zum
  · exact Zun
  · exact Zuo
  · exact Zup
set_option maxRecDepth 16384 in
def ZAt : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(0,[]),(1,[]),(2,[]),(1,[(0,0,1)]),(2,[(0,0,1)]),(3,[]),(2,[(0,0,1),(1,2,4)]),(1,[(0,0,1),(1,2,4)]),(4,[]),(1,[(0,0,1),(1,0,3)]),(2,[(0,0,1),(1,0,3)]),(5,[]),(2,[(1,0,2)]),(6,[]),(0,[(1,1,2)]),(7,[]),(0,[(2,1,2)]),(0,[(1,2,3)]),(8,[]),(0,[(3,2,3)]),(1,[(2,1,2)]),(2,[(2,1,2)]),(1,[(2,1,2),(3,2,3)]),(9,[]),(0,[(0,1,3)]),(2,[(1,2,3)]),(1,[(1,2,3)]),(0,[(1,1,3)]),(0,[(2,1,3)]),(2,[(3,2,3)]),(1,[(3,2,3)]),(0,[(3,1,3)])]
set_option maxRecDepth 16384 in
def Zjb : ZH := (ZAt.map (ZK true ZlD),[],[[]],[2,3,9,10,11,13,14,15,16,17,18,19,20,21],[0,1,4,5,6,7,8,12,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyA : ZE true Zar Zab Zjb := Zy (Zt Zqd (by decide +kernel)) (by decide +kernel)
def ZyB : List Nat := [4,8,512,1024,2048,8192,16384,32768,65536,131072,262144,524288,1048576,2097152]
def ZyC : List Nat := [1,2,16,32,64,128,256,4096,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def Zuq := Zf Zjb.cuts
def Zur := Zf (Zjb.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zci : ZD true Zar Zab Zrs Zjb 33 33 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) ZyB ZyC Zuq Zur := Zu ZaH ZyA (by decide +kernel)
set_option maxRecDepth 16384 in
def Zec : List (List Nat) := [[9,12,19,16,5,1,4,2,14,3,24,33,13,27,30,22],[26,21,34,0,28,36,35,37,38,29,31,32,25,39,40,8],[7,41,42,15,18,23,11,6,10,46,17,45,20,47,48,43],[44]]
set_option maxRecDepth 16384 in
def Zhm : List (List Nat) := [[w71,w1,w124,w24]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zus : Zr true Zab 3 Zhm := Zi (nl := 0) (nx := []) (Zb Zec 0 []) Zci (Zq true Zab 2) rfl rfl (by decide +kernel)
def Zut := Zf Zhm
set_option maxRecDepth 16384 in
lemma Zuu : 1 = Zhm.length := rfl
set_option maxRecDepth 16384 in
def Zhn : List (List Nat) := [[w71,w1,w77,w5,w24],[w1,w77,w32,w5,w24],[w71,w238,w1,w2,w4],[w71,w1,w2,w124,w0],[w1,w2,w124,w0,w42],[w1,w5,w124,w0,w24],[w1,0xc0c0ffc0c0c0ffc0,w2,w5,w0],[w1,w2,w5,0xffc0c0c0ffc0c0c0,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuv : Zr true Zab 4 Zhn := Zi (nl := 1) (nx := Zut) (Zb Zec 2 [3595]) Zci Zus Zuu rfl (by decide +kernel)
def Zuw := Zf Zhn
set_option maxRecDepth 16384 in
lemma Zux : 8 = Zhn.length := rfl
set_option maxRecDepth 16384 in
def Zho : List (List Nat) := [[w71,w122,w1,w2,w4,w5],[w71,w1,w77,w2,w5,w0],[w71,w1,w2,w4,w5,w24],[w140,w21,w1,w2,w5,w0],[w140,w1,w2,w5,w0,w42],[w21,w1,w77,w2,w5,w0],[w1,w77,w2,w32,w5,w0],[w1,w77,w2,w5,w0,w42],[w1,w77,w5,w0,w24],[w1,w2,w4,w32,w5,w24],[w156,w1,w2,w4,w5,w0],[w238,w1,w2,w4,w5,w0],[w1,w2,w4,w5,0xff33ff00ff33ff00,w0],[w1,w2,w4,w5,w0,w138],[w1,w2,w5,w124,w0],[w1,w4,w5,w187,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuy : Zr true Zab 5 Zho := Zi (nl := 8) (nx := Zuw) (Zb Zec 85 [0x4bbb0b00bab02c46,0x3c6401144b2acac,0xbcbcdc00cb467b01,0x7b000b7b100db0e1,0x541bb105014410,0xc5c5c4c5c4c00411,0xeaabcb0e0db1e04,0x110e288]) Zci Zuv Zux rfl (by decide +kernel)
def Zuz := Zf Zho
set_option maxRecDepth 16384 in
lemma ZuA : 16 = Zho.length := rfl
set_option maxRecDepth 16384 in
def Zhp : List (List Nat) := [[w71,w1,w2,w4,w5,w0],[w140,w1,w2,w5,w0],[w21,w1,w2,w4,w5,w0],[w53,w1,w2,w4,w5,w0],[w122,w1,w2,w4,w5,w0],[w1,w77,w2,w5,w0],[w1,w2,w4,w32,w5,w0],[w1,w2,w4,w5,w46,w0],[w1,w2,w4,w5,w0,w24],[w1,w2,w4,w5,w0,w42]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuB : Zr true Zab 6 Zhp := Zi (nl := 16) (nx := Zuz) (Zb Zec 270 [0xeeb00112240e2622,0xa0e2a5b0e2cccc21,0xbe032e20bbbeb7b2,0x6b6b2e4b2e6b7e05,0xefb2e3bab2cb25e0,0xb335b30e0c001100,0xc0cdb33b3bfbfb3,0x2e140e16113233ab,0x80e131ec12e00e8b,0x611990e10fc03e18,0x210d10e00e8b1e1,0xb301d03e18811e,0x2d2e0662e42e69e,0xadb7b3c2c0e06cae,0x1c2c31ea62241e2,0x1e1c337c10203d21,0xe10e1b0e3233e202,0xe1001e13e1b60e80,0xd13008c8c4e08c01,0x1161141e1881e14,0x4e09c0e11e00e16c,0xb005d112bb7c9c9c,0xb5b4e2b5b5b2b2b5,0xe9bcb9b10109b3c5,0x220e32321]) Zci Zuy ZuA rfl (by decide +kernel)
def ZuC := Zf Zhp
set_option maxRecDepth 16384 in
lemma ZuD : 10 = Zhp.length := rfl
set_option maxRecDepth 16384 in
def Zhq : List (List Nat) := [[w1,w2,w4,w5,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuE : Zr true Zab 7 Zhq := Zi (nl := 10) (nx := ZuC) (Zb Zec 29 [0xe5db5772e98e71e9,0x1e5cb06c0ab03c01,0xbb0b7c2c2e57b]) Zci ZuB ZuD rfl (by decide +kernel)
def ZBU := Zf Zhq
set_option maxRecDepth 16384 in
lemma ZBV : 1 = Zhq.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAu : ZN true Zar Zab 8 := Zs ZaH ZuE (by decide +kernel)

def ZbT : Nat := 550274379777505186
def Zdi : List Nat := [0,1,2,3,4]
def Zrt : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,3,7),(3,0,8),(4,12,28)]
set_option maxHeartbeats 0 in
lemma Zjc : Zv ZbT Zdi Zrt = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZuF : Zc true Zdi ZbT (4294901760,6,[0,1,2,3],false) := Zk (w := 16) Zjc Zdf Zly (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZlE : List ZB := [(4294901760,6,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqe : ∀ p ∈ ZlE, Zc true Zdi ZbT p := by
  intro p hp
  simp only [ZlE, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZuF
set_option maxRecDepth 16384 in
def ZAv : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zjd : ZH := (ZAv.map (ZK true ZlE),[],[[]],[1,5,7,8,9,10,12,13,14,15,17,21,23,24,25,26],[0,2,3,4,6,11,16,18,19,20,22,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyD : ZE true Zdi ZbT Zjd := Zy (Zt Zqe (by decide +kernel)) (by decide +kernel)
def ZyE : List Nat := [2,32,128,256,512,1024,4096,8192,16384,32768,131072,2097152,8388608,16777216,33554432,67108864]
def ZyF : List Nat := [1,4,8,16,64,2048,65536,262144,524288,1048576,4194304,134217728,268435456,536870912,1073741824,2147483648]
def ZuG := Zf Zjd.cuts
def ZuH := Zf (Zjd.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuI : ZD true Zdi ZbT Zrt Zjd 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) ZyE ZyF ZuG ZuH := Zu Zjc ZyD (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAw : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhr : List (List Nat) := [[w1,w2,w4,w5,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuJ : Zr true ZbT 6 Zhr := Zi (nl := 0) (nx := []) (Zb ZAw 2 [126944]) ZuI (Zq true ZbT 5) rfl rfl (by decide +kernel)
def ZBW := Zf Zhr
set_option maxRecDepth 16384 in
lemma ZBX : 1 = Zhr.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAx : ZN true Zdi ZbT 7 := Zs Zjc ZuJ (by decide +kernel)

def ZbU : Nat := 12304021926451391168
def Zdj : List Nat := [0,1,2,3]
def Zru : List (Nat × Nat × Nat) := [(0,8,9),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
lemma Zed : Zv ZbU Zdj Zru = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZuK : Zc true Zdj ZbU (61680,3,[0,1,3],false) := Zk (w := 4) Zed Zbg ZbM (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZlF : List ZB := [(61680,3,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqf : ∀ p ∈ ZlF, Zc true Zdj ZbU p := by
  intro p hp
  simp only [ZlF, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZuK
set_option maxRecDepth 16384 in
def ZAy : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zje : ZH := (ZAy.map (ZK true ZlF),[],[[]],[6,7,9,11,13,15],[0,1,2,3,4,5,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyG : ZE true Zdj ZbU Zje := Zy (Zt Zqf (by decide +kernel)) (by decide +kernel)
def ZyH : List Nat := [64,128,512,2048,8192,32768]
def ZyI : List Nat := [1,2,4,8,16,32,256,1024,4096,16384]
def ZuL := Zf Zje.cuts
def ZuM := Zf (Zje.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuN : ZD true Zdj ZbU Zru Zje 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 ZyH ZyI ZuL ZuM := Zu Zed ZyG (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAz : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhs : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuO : Zr true ZbU 3 Zhs := Zi (nl := 0) (nx := []) (Zb ZAz 1 [0]) ZuN (Zq true ZbU 2) rfl rfl (by decide +kernel)
def ZBY := Zf Zhs
set_option maxRecDepth 16384 in
lemma ZBZ : 1 = Zhs.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrv : ZN true Zdj ZbU 4 := Zs Zed ZuO (by decide +kernel)

def ZbV : Nat := 16909539685719261376
def Zdk : List Nat := [0,1,2,3,4]
def Zrw : List (Nat × Nat × Nat) := [(0,16,17),(1,4,6),(2,2,6),(3,22,30),(4,1,17)]
set_option maxHeartbeats 0 in
lemma Zjf : Zv ZbV Zdk Zrw = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZuP : Zc true Zdk ZbV (16711935,4,[0,1,2,4],false) := Zk (w := 0) Zjf Zed Zrv (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZlG : List ZB := [(16711935,4,[0,1,2,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqg : ∀ p ∈ ZlG, Zc true Zdk ZbV p := by
  intro p hp
  simp only [ZlG, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZuP
set_option maxRecDepth 16384 in
def ZAA : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)])]
set_option maxRecDepth 16384 in
def Zjg : ZH := (ZAA.map (ZK true ZlG),[],[[]],[6,7,14,15,17,19,21,23,25,27,29,30,31],[0,1,2,3,4,5,8,9,10,11,12,13,16,18,20,22,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyJ : ZE true Zdk ZbV Zjg := Zy (Zt Zqg (by decide +kernel)) (by decide +kernel)
def ZyK : List Nat := [64,128,16384,32768,131072,524288,2097152,8388608,33554432,134217728,536870912,1073741824,2147483648]
def ZyL : List Nat := [1,2,4,8,16,32,256,512,1024,2048,4096,8192,65536,262144,1048576,4194304,16777216,67108864,268435456]
def ZuQ := Zf Zjg.cuts
def ZuR := Zf (Zjg.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuS : ZD true Zdk ZbV Zrw Zjg 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) ZyK ZyL ZuQ ZuR := Zu Zjf ZyJ (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAB : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zht : List (List Nat) := [[w1,w2,w4,w5,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuT : Zr true ZbV 4 Zht := Zi (nl := 0) (nx := []) (Zb ZAB 1 [0]) ZuS (Zq true ZbV 3) rfl rfl (by decide +kernel)
def ZCa := Zf Zht
set_option maxRecDepth 16384 in
lemma ZCb : 1 = Zht.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAC : ZN true Zdk ZbV 5 := Zs Zjf ZuT (by decide +kernel)

def ZbW : Nat := 36010028020264686
def Zdl : List Nat := [0,1,2,3,4]
def Zrx : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,19,23),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
lemma Zjh : Zv ZbW Zdl Zrx = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZuU : Zc true Zdl ZbW (16711935,6,[0,1,4,2],false) := Zk (w := 0) Zjh Zdb Zls (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZlH : List ZB := [(16711935,6,[0,1,4,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqh : ∀ p ∈ ZlH, Zc true Zdl ZbW p := by
  intro p hp
  simp only [ZlH, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZuU
set_option maxRecDepth 16384 in
def ZAD : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zji : ZH := (ZAD.map (ZK true ZlH),[],[[]],[1,2,3,5,6,7,9,10,11,13,14,15,16,17,18,19,20,21,22],[0,4,8,12,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyM : ZE true Zdl ZbW Zji := Zy (Zt Zqh (by decide +kernel)) (by decide +kernel)
def ZyN : List Nat := [2,4,8,32,64,128,512,1024,2048,8192,16384,32768,65536,131072,262144,524288,1048576,2097152,4194304]
def ZyO : List Nat := [1,16,256,4096,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def ZuV := Zf Zji.cuts
def ZuW := Zf (Zji.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuX : ZD true Zdl ZbW Zrx Zji 1 1 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) ZyN ZyO ZuV ZuW := Zu Zjh ZyM (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAE : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhu : List (List Nat) := [[w1,w2,w4,w5,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuY : Zr true ZbW 6 Zhu := Zi (nl := 0) (nx := []) (Zb ZAE 2 [135136]) ZuX (Zq true ZbW 5) rfl rfl (by decide +kernel)
def ZCc := Zf Zhu
set_option maxRecDepth 16384 in
lemma ZCd : 1 = Zhu.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAF : ZN true Zdl ZbW 7 := Zs Zjh ZuY (by decide +kernel)

def ZcB : Nat := 12163282290579646668
def Zee : List Nat := [0,1,2,3]
def Zry : List (Nat × Nat × Nat) := [(0,10,11),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
lemma Zjj : Zv ZcB Zee Zry = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zrz : List ZB := []
lemma Zqi : ∀ p ∈ Zrz, Zc true Zee ZcB p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZAG : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zjk : ZH := (ZAG.map (ZK true Zrz),[],[[]],[2,3,6,7,11,13,15],[0,1,4,5,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyP : ZE true Zee ZcB Zjk := Zy (Zt Zqi (by decide +kernel)) (by decide +kernel)
def ZyQ : List Nat := [4,8,64,128,2048,8192,32768]
def ZyR : List Nat := [1,2,16,32,256,512,1024,4096,16384]
def ZuZ := Zf Zjk.cuts
def Zva := Zf (Zjk.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvb : ZD true Zee ZcB Zry Zjk 0 0 511 7 9 512 18049651735527937 9223372036854775807 ZyQ ZyR ZuZ Zva := Zu Zjj ZyP (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAH : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhv : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvc : Zr true ZcB 3 Zhv := Zi (nl := 0) (nx := []) (Zb ZAH 0 []) Zvb (Zq true ZcB 2) rfl rfl (by decide +kernel)
def ZCe := Zf Zhv
set_option maxRecDepth 16384 in
lemma ZCf : 1 = Zhv.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrA : ZN true Zee ZcB 4 := Zs Zjj Zvc (by decide +kernel)

def ZbX : Nat := 9867537350239750384
def Zdm : List Nat := [0,1,2,3]
def ZrB : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
lemma Zjl : Zv ZbX Zdm ZrB = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zvd : Zc true Zdm ZbX (52428,3,[0,2,3],false) := Zk (w := 2) Zjl Zbg ZbM (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZlI : List ZB := [(52428,3,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqj : ∀ p ∈ ZlI, Zc true Zdm ZbX p := by
  intro p hp
  simp only [ZlI, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zvd
set_option maxRecDepth 16384 in
def ZAI : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zjm : ZH := (ZAI.map (ZK true ZlI),[],[[]],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyS : ZE true Zdm ZbX Zjm := Zy (Zt Zqj (by decide +kernel)) (by decide +kernel)
def ZyT : List Nat := [16,32,64,128,2048,32768]
def ZyU : List Nat := [1,2,4,8,256,512,1024,4096,8192,16384]
def Zve := Zf Zjm.cuts
def Zvf := Zf (Zjm.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvg : ZD true Zdm ZbX ZrB Zjm 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 ZyT ZyU Zve Zvf := Zu Zjl ZyS (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAJ : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhw : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvh : Zr true ZbX 3 Zhw := Zi (nl := 0) (nx := []) (Zb ZAJ 1 [0]) Zvg (Zq true ZbX 2) rfl rfl (by decide +kernel)
def ZCg := Zf Zhw
set_option maxRecDepth 16384 in
lemma ZCh : 1 = Zhw.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAK : ZN true Zdm ZbX 4 := Zs Zjl Zvh (by decide +kernel)

def ZaO : Nat := 12144221311614906608
def Zbz : List Nat := [0,1,2,3,4]
def ZrC : List (Nat × Nat × Nat) := [(0,18,19),(1,17,19),(2,0,4),(3,21,29),(4,3,19)]
set_option maxHeartbeats 0 in
lemma ZcC : Zv ZaO Zbz ZrC = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zvi : Zc true Zbz ZaO (2863311530,4,[2,1,4,3],false) := Zk (w := 1) ZcC ZgN Zln (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvj : Zc true Zbz ZaO (4278255360,4,[0,2,1,4],false) := Zk (w := 8) ZcC Zjj ZrA (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvk : Zc true Zbz ZaO (16711935,4,[0,1,2,4],false) := Zk (w := 0) ZcC Zjl ZAK (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvl : Zc true Zbz ZaO (13369548,3,[0,2,4],false) := Zk (w := 2) ZcC Zbg ZbM (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZlJ : List ZB := [(2863311530,4,[2,1,4,3],false),(4278255360,4,[0,2,1,4],false),(16711935,4,[0,1,2,4],false),(13369548,3,[0,2,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqk : ∀ p ∈ ZlJ, Zc true Zbz ZaO p := by
  intro p hp
  simp only [ZlJ, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact Zvi
  · exact Zvj
  · exact Zvk
  · exact Zvl
set_option maxRecDepth 16384 in
def ZAL : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
set_option maxRecDepth 16384 in
def Zjn : ZH := (ZAL.map (ZK true ZlJ),[],[[]],[4,5,6,7,12,13,14,15,19,23,27,29,31],[0,1,2,3,8,9,10,11,16,17,18,20,21,22,24,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyV : ZE true Zbz ZaO Zjn := Zy (Zt Zqk (by decide +kernel)) (by decide +kernel)
def ZyW : List Nat := [16,32,64,128,4096,8192,16384,32768,524288,8388608,134217728,536870912,2147483648]
def ZyX : List Nat := [1,2,4,8,256,512,1024,2048,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,1073741824]
def Zvm := Zf Zjn.cuts
def Zvn := Zf (Zjn.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZkN : ZD true Zbz ZaO ZrC Zjn 4 4 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) ZyW ZyX Zvm Zvn := Zu ZcC ZyV (by decide +kernel)
set_option maxRecDepth 16384 in
def ZrD : List (List Nat) := [[0,3,1,4,5,2]]
set_option maxRecDepth 16384 in
def Zhx : List (List Nat) := [[w15,w2,w4,w5,w0],[w1,w22,w4,w5,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvo : Zr true ZaO 4 Zhx := Zi (nl := 0) (nx := []) (Zb ZrD 0 []) ZkN (Zq true ZaO 3) rfl rfl (by decide +kernel)
def Zvp := Zf Zhx
set_option maxRecDepth 16384 in
lemma Zvq : 2 = Zhx.length := rfl
set_option maxRecDepth 16384 in
def Zhy : List (List Nat) := [[w1,w2,w4,w5,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvr : Zr true ZaO 5 Zhy := Zi (nl := 2) (nx := Zvp) (Zb ZrD 12 [0x25211411031e0]) ZkN Zvo Zvq rfl (by decide +kernel)
def ZCi := Zf Zhy
set_option maxRecDepth 16384 in
lemma ZCj : 1 = Zhy.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAM : ZN true Zbz ZaO 6 := Zs ZcC Zvr (by decide +kernel)

def ZbY : Nat := 4539134736135503614
def Zdn : List Nat := [0,1,2,3]
def ZrE : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
lemma Zjo : Zv ZbY Zdn ZrE = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zvs : Zc true Zdn ZbY (65280,4,[0,1,2],false) := Zk (w := 8) Zjo ZcA ZiY (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZlK : List ZB := [(65280,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zql : ∀ p ∈ ZlK, Zc true Zdn ZbY p := by
  intro p hp
  simp only [ZlK, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zvs
set_option maxRecDepth 16384 in
def ZAN : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zjp : ZH := (ZAN.map (ZK true ZlK),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyY : ZE true Zdn ZbY Zjp := Zy (Zt Zql (by decide +kernel)) (by decide +kernel)
def ZyZ : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192]
def Zza : List Nat := [1,256,16384,32768]
def Zvt := Zf Zjp.cuts
def Zvu := Zf (Zjp.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvv : ZD true Zdn ZbY ZrE Zjp 1 1 15 12 4 16 18764998447377 281474976710655 ZyZ Zza Zvt Zvu := Zu Zjo ZyY (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAO : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhz : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvw : Zr true ZbY 4 Zhz := Zi (nl := 0) (nx := []) (Zb ZAO 2 [1504]) Zvv (Zq true ZbY 3) rfl rfl (by decide +kernel)
def ZCk := Zf Zhz
set_option maxRecDepth 16384 in
lemma ZCl : 1 = Zhz.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAP : ZN true Zdn ZbY 5 := Zs Zjo Zvw (by decide +kernel)

def ZaP : Nat := 538086671337892602
def Zbj : List Nat := [0,1,2,3,4]
def ZrF : List (Nat × Nat × Nat) := [(0,0,1),(1,17,19),(2,0,4),(3,4,12),(4,0,16)]
set_option maxHeartbeats 0 in
lemma ZbZ : Zv ZaP Zbj ZrF = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zvx : Zc true Zbj ZaP (13369548,4,[2,0,4],false) := Zk (w := 2) ZbZ ZcA ZiY (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvy : Zc true Zbj ZaP (858993459,5,[0,4,2,3],false) := Zk (w := 0) ZbZ Zcz Zlv (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvz : Zc true Zbj ZaP (983055,4,[0,4,1],false) := Zk (w := 0) ZbZ Zcu ZiK (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvA : Zc true Zbj ZaP (286331153,3,[4,2,3],false) := Zk (w := 0) ZbZ Zak Zan (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvB : Zc true Zbj ZaP (3435973836,6,[2,3,0,4],false) := Zk (w := 2) ZbZ Zby ZlB (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZlL : List ZB := [(13369548,4,[2,0,4],false),(858993459,5,[0,4,2,3],false),(983055,4,[0,4,1],false),(286331153,3,[4,2,3],false),(3435973836,6,[2,3,0,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqm : ∀ p ∈ ZlL, Zc true Zbj ZaP p := by
  intro p hp
  simp only [ZlL, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact Zvx
  · exact Zvy
  · exact Zvz
  · exact ZvA
  · exact ZvB
set_option maxRecDepth 16384 in
def ZAQ : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[(1,2,3)]),(4,[(3,2,3)])]
set_option maxRecDepth 16384 in
def Zjq : ZH := (ZAQ.map (ZK true ZlL),[],[[]],[1,3,4,5,6,7,9,11,13,15,16,17,18,20,21,22,24,25,26],[0,2,8,10,12,14,19,23,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzb : ZE true Zbj ZaP Zjq := Zy (Zt Zqm (by decide +kernel)) (by decide +kernel)
def Zzc : List Nat := [2,8,16,32,64,128,512,2048,8192,32768,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864]
def Zzd : List Nat := [1,4,256,1024,4096,16384,524288,8388608,134217728,268435456,536870912,1073741824,2147483648]
def ZvC := Zf Zjq.cuts
def ZvD := Zf (Zjq.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvE : ZD true Zbj ZaP ZrF Zjq 6 6 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) Zzc Zzd ZvC ZvD := Zu ZbZ Zzb (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAR : List (List Nat) := [[2,5,1,0,3,4]]
set_option maxRecDepth 16384 in
def ZhA : List (List Nat) := [[w1,w2,w4,w5,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvF : Zr true ZaP 6 ZhA := Zi (nl := 0) (nx := []) (Zb ZAR 17 [0xe27e14545e0331e2,0x7e02e31]) ZvE (Zq true ZaP 5) rfl rfl (by decide +kernel)
def ZCm := Zf ZhA
set_option maxRecDepth 16384 in
lemma ZCn : 1 = ZhA.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAS : ZN true Zbj ZaP 7 := Zs ZbZ ZvF (by decide +kernel)

def Zca : Nat := 552262331160725418
def Zdo : List Nat := [0,1,2,3]
def ZrG : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
lemma Zjr : Zv Zca Zdo ZrG = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZvG : Zc true Zdo Zca (3855,4,[0,3,1],false) := Zk (w := 0) Zjr Zcu ZiK (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZlM : List ZB := [(3855,4,[0,3,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqn : ∀ p ∈ ZlM, Zc true Zdo Zca p := by
  intro p hp
  simp only [ZlM, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZvG
set_option maxRecDepth 16384 in
def ZAT : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zjs : ZH := (ZAT.map (ZK true ZlM),[],[[]],[1,3,5,7,8,9,10],[0,2,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zze : ZE true Zdo Zca Zjs := Zy (Zt Zqn (by decide +kernel)) (by decide +kernel)
def Zzf : List Nat := [2,8,32,128,256,512,1024]
def Zzg : List Nat := [1,4,16,64,2048,4096,8192,16384,32768]
def ZvH := Zf Zjs.cuts
def ZvI := Zf (Zjs.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvJ : ZD true Zdo Zca ZrG Zjs 1 1 511 7 9 512 18049651735527937 9223372036854775807 Zzf Zzg ZvH ZvI := Zu Zjr Zze (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAU : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZhB : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvK : Zr true Zca 4 ZhB := Zi (nl := 0) (nx := []) (Zb ZAU 2 [1504]) ZvJ (Zq true Zca 3) rfl rfl (by decide +kernel)
def ZCo := Zf ZhB
set_option maxRecDepth 16384 in
lemma ZCp : 1 = ZhB.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAV : ZN true Zdo Zca 5 := Zs Zjr ZvK (by decide +kernel)

def Zcb : Nat := 3381691970726276846
def Zdp : List Nat := [0,1,2,3]
def ZrH : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
lemma Zjt : Zv Zcb Zdp ZrH = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZvL : Zc true Zdp Zcb (65280,3,[0,1,2],false) := Zk (w := 8) Zjt Zak Zan (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZlN : List ZB := [(65280,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqo : ∀ p ∈ ZlN, Zc true Zdp Zcb p := by
  intro p hp
  simp only [ZlN, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZvL
set_option maxRecDepth 16384 in
def ZAW : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zju : ZH := (ZAW.map (ZK true ZlN),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzh : ZE true Zdp Zcb Zju := Zy (Zt Zqo (by decide +kernel)) (by decide +kernel)
def Zzi : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def Zzj : List Nat := [1,16,256,4096,16384,32768]
def ZvM := Zf Zju.cuts
def ZvN := Zf (Zju.kws.map Zw)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvO : ZD true Zdp Zcb ZrH Zju 1 1 63 10 6 64 18300341342965825 1152921504606846975 Zzi Zzj ZvM ZvN := Zu Zjt Zzh (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAX : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZhC : List (List Nat) := [[w1,w2,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvP : Zr true Zcb 3 ZhC := Zi (nl := 0) (nx := []) (Zb ZAX 1 [0]) ZvO (Zq true Zcb 2) rfl rfl (by decide +kernel)
def ZCq := Zf ZhC
set_option maxRecDepth 16384 in
lemma ZCr : 1 = ZhC.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAY : ZN true Zdp Zcb 4 := Zs Zjt ZvP (by decide +kernel)

def Zg : Nat := 508887990328557738
set_option maxHeartbeats 0 in
lemma ZvQ : Zg < 2 ^ 64 := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZvR : ZaY Zg stop_T = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZvS : Zc true stop_R stop_T (1085102592571150095,8,[5,4,1,0,3],false) := Zk (w := 0) stop_B Zbi ZAl (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvT : Zc true stop_R stop_T (17361641481138401520,8,[1,0,3,5,4],false) := Zk (w := 4) stop_B ZaH ZAu (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvU : Zc true stop_R stop_T (18374966859414961920,9,[5,1,2,0,4],false) := Zk (w := 8) stop_B Zah Zre (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvV : Zc true stop_R stop_T (3689348814741910323,7,[0,3,5,4,2],false) := Zk (w := 0) stop_B Zjc ZAx (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvW : Zc true stop_R stop_T (23925738098196565,5,[1,4,5,2],false) := Zk (w := 0) stop_B Zko ZxD (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvX : Zc true stop_R stop_T (18446462603027742720,5,[2,0,3,1,5],true) := Zk (w := 16) stop_B Zjf ZAC (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvY : Zc true stop_R stop_T (12297641735351828480,4,[3,2,5,1],true) := Zk (w := 17) stop_B ZgN Zln (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvZ : Zc true stop_R stop_T (50529027,3,[4,0,3],false) := Zk (w := 0) stop_B Zak Zan (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zwa : Zc true stop_R stop_T (18446744069414584320,7,[0,1,3,2,4],false) := Zk (w := 32) stop_B Zjh ZAF (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zwb : Zc true stop_R stop_T (3472328296227680304,6,[0,3,5,4],false) := Zk (w := 4) stop_B Zdf Zly (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqp : Zc true stop_R stop_T (12297829382473034410,6,[4,2,3,1,5],true) := Zk (w := 1) stop_B ZcC ZAM (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqq : Zc true stop_R stop_T (1085102592318504960,6,[0,1,4,3],false) := Zk (w := 32) stop_B Zdb Zls (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqr : Zc true stop_R stop_T (23925738092625920,3,[1,4,2],false) := Zk (w := 32) stop_B Zak Zan (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqs : Zc true stop_R stop_T (3689292520605548544,4,[2,0,3,5],true) := Zk (w := 16) stop_B Zed Zrv (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqt : Zc true stop_R stop_T (19140590478557252,4,[4,5,2],false) := Zk (w := 2) stop_B Zcu ZiK (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqu : Zc true stop_R stop_T (9838263505978427528,4,[4,3,2,5],true) := Zk (w := 3) stop_B Zjj ZrA (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqv : Zc true stop_R stop_T (2459528347070365696,3,[2,3,5],true) := Zk (w := 17) stop_B Zbg ZbM (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqw : Zc true stop_R stop_T (202116108,3,[4,0,3],false) := Zk (w := 2) stop_B Zak Zan (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqx : Zc true stop_R stop_T (57421771435671756,5,[0,4,5,2],false) := Zk (w := 2) stop_B Zjo ZAP (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqy : Zc true stop_R stop_T (13889313184910721216,6,[0,3,5,4],false) := Zk (w := 6) stop_B Zby ZlB (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqz : Zc true stop_R stop_T (14757395258967641292,7,[5,2,0,3,4],false) := Zk (w := 2) stop_B ZbZ ZAS (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZqA : Zc true stop_R stop_T (14699973487531969536,5,[5,2,0,4],false) := Zk (w := 10) stop_B Zjr ZAV (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZqB : Zc true stop_R stop_T (16557098929935,4,[5,0,1,3],false) := Zk (w := 0) stop_B Zdd ZiT (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZqC : Zc true stop_R stop_T (14355442858917939,4,[0,4,2,5],false) := Zk (w := 0) stop_B Zjt ZAY (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZqD : Zc true stop_R stop_T (14355442855575552,3,[0,4,2],false) := Zk (w := 32) stop_B Zak Zan (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZqE : Zc true stop_R stop_T (18374966855136706560,6,[0,1,2,4],false) := Zk (w := 40) stop_B Zkh Zxd (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZqF : Zc true stop_R stop_T (67555025218437360,5,[0,1,4,5],false) := Zk (w := 4) stop_B Zeb Zrr (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZqG : Zc true stop_R stop_T (22518341739479120,4,[1,4,5],false) := Zk (w := 4) stop_B ZgL ZpI (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZqH : Zc true stop_R stop_T (1080880403243335680,5,[0,1,4],false) := Zk (w := 40) stop_B ZdB ZjX (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZqI : Zc true stop_R stop_T (3674993371882992384,6,[5,0,4,2],false) := Zk (w := 8) stop_B Zkf ZwW (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZqJ : Zc true stop_R stop_T (868082074056920076,5,[5,4,0,3],false) := Zk (w := 2) stop_B Zcz Zlv (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZqK : Zc true stop_R stop_T (18374686483949813760,4,[0,2,5,1],true) := Zk (w := 24) stop_B ZgN Zln (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZqL : Zc true stop_R stop_T (264913582878960,4,[5,0,1,3],false) := Zk (w := 4) stop_B Zdd ZiT (by decide +kernel)
set_option maxRecDepth 16384 in
def ZlO : List ZB := [(1085102592571150095,8,[5,4,1,0,3],false),(17361641481138401520,8,[1,0,3,5,4],false),(18374966859414961920,9,[5,1,2,0,4],false),(3689348814741910323,7,[0,3,5,4,2],false),(23925738098196565,5,[1,4,5,2],false),(18446462603027742720,5,[2,0,3,1,5],true),(12297641735351828480,4,[3,2,5,1],true),(50529027,3,[4,0,3],false),(18446744069414584320,7,[0,1,3,2,4],false),(3472328296227680304,6,[0,3,5,4],false),(12297829382473034410,6,[4,2,3,1,5],true),(1085102592318504960,6,[0,1,4,3],false),(23925738092625920,3,[1,4,2],false),(3689292520605548544,4,[2,0,3,5],true),(19140590478557252,4,[4,5,2],false),(9838263505978427528,4,[4,3,2,5],true),(2459528347070365696,3,[2,3,5],true),(202116108,3,[4,0,3],false),(57421771435671756,5,[0,4,5,2],false),(13889313184910721216,6,[0,3,5,4],false),(14757395258967641292,7,[5,2,0,3,4],false),(14699973487531969536,5,[5,2,0,4],false),(16557098929935,4,[5,0,1,3],false),(14355442858917939,4,[0,4,2,5],false),(14355442855575552,3,[0,4,2],false),(18374966855136706560,6,[0,1,2,4],false),(67555025218437360,5,[0,1,4,5],false),(22518341739479120,4,[1,4,5],false),(1080880403243335680,5,[0,1,4],false),(3674993371882992384,6,[5,0,4,2],false),(868082074056920076,5,[5,4,0,3],false),(18374686483949813760,4,[0,2,5,1],true),(264913582878960,4,[5,0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqM : ∀ p ∈ ZlO, Zc true stop_R stop_T p := by
  intro p hp
  simp only [ZlO, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ZvS
  · exact ZvT
  · exact ZvU
  · exact ZvV
  · exact ZvW
  · exact ZvX
  · exact ZvY
  · exact ZvZ
  · exact Zwa
  · exact Zwb
  · exact Zqp
  · exact Zqq
  · exact Zqr
  · exact Zqs
  · exact Zqt
  · exact Zqu
  · exact Zqv
  · exact Zqw
  · exact Zqx
  · exact Zqy
  · exact Zqz
  · exact ZqA
  · exact ZqB
  · exact ZqC
  · exact ZqD
  · exact ZqE
  · exact ZqF
  · exact ZqG
  · exact ZqH
  · exact ZqI
  · exact ZqJ
  · exact ZqK
  · exact ZqL
set_option maxRecDepth 16384 in
def ZAZ : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,2,3)]),(1,[(0,0,1)]),(2,[(0,1,3)]),(3,[]),(0,[(0,2,3),(1,1,5)]),(1,[(0,0,1),(1,4,5)]),(2,[(0,1,3),(1,4,5)]),(2,[(1,1,4),(0,3,5)]),(2,[(1,3,4)]),(3,[(0,0,1)]),(4,[]),(5,[(0,1,2)]),(6,[]),(0,[(0,3,4)]),(2,[(1,3,4),(0,0,2)]),(2,[(1,3,4),(0,0,4)]),(3,[(0,3,4)]),(2,[(0,2,4),(0,1,3),(1,4,6)]),(7,[]),(2,[(0,1,3),(1,4,5),(0,2,6)]),(4,[(0,2,3)]),(2,[(1,1,4),(0,0,2)]),(3,[(0,2,4)]),(8,[]),(9,[]),(10,[]),(10,[(0,1,4)]),(0,[(0,2,3),(1,2,3)]),(11,[(0,0,1),(1,0,1)]),(12,[]),(1,[(0,1,2)]),(8,[(0,0,2)]),(1,[(0,1,2),(1,1,4)]),(8,[(0,0,2),(1,0,4)]),(3,[(0,0,1),(1,0,3)]),(13,[(0,1,2)]),(14,[]),(0,[(0,2,3),(0,3,4)]),(2,[(0,1,3),(0,2,4)]),(3,[(0,0,1),(0,3,4)]),(8,[(0,0,2),(0,3,4)]),(4,[(0,1,3)]),(1,[(0,0,1),(0,1,2)]),(3,[(0,0,1),(0,2,4)]),(14,[(0,1,2)]),(15,[]),(3,[(1,0,3)]),(13,[]),(11,[(0,0,1)]),(16,[]),(0,[(0,2,3),(1,1,2)]),(17,[]),(2,[(0,0,1),(0,2,4),(2,0,6)]),(2,[(0,1,3),(0,0,2)]),(1,[(0,1,2),(1,0,1)]),(0,[(0,3,4),(0,0,2)]),(0,[(0,3,4),(1,2,3),(0,0,6)]),(10,[(0,0,4)]),(0,[(0,3,4),(1,2,3)]),(18,[(0,1,3)]),(11,[(0,0,3),(1,0,1)]),(19,[(0,0,1)]),(1,[(1,0,1)]),(2,[(1,1,3)]),(20,[]),(0,[(0,1,2),(1,2,3)]),(20,[(0,0,1)]),(2,[(0,1,4),(1,1,3)]),(2,[(1,1,3),(0,0,1)]),(2,[(1,1,3),(0,0,1),(0,2,4)]),(21,[]),(0,[(1,2,3),(0,4,5)]),(11,[(1,0,1),(0,3,4)]),(21,[(0,0,1)]),(19,[]),(22,[]),(2,[(1,1,3),(0,0,5)]),(1,[(1,0,1),(0,3,5),(1,4,6)]),(0,[(1,2,3),(0,0,5)]),(8,[(1,0,1)]),(2,[(0,0,2),(1,1,3),(0,0,6)]),(2,[(1,1,3),(0,2,4)]),(0,[(1,2,3)]),(11,[(1,0,1)]),(2,[(1,1,3),(0,2,4),(2,0,6)]),(2,[(1,1,3),(0,0,2)]),(2,[(1,1,3),(0,0,4)]),(2,[(0,0,4),(1,1,3),(3,5,6)]),(0,[]),(1,[]),(2,[]),(1,[(0,0,1),(0,1,2),(1,3,6)]),(1,[(0,1,2),(1,3,5)]),(1,[(1,1,4),(0,1,2),(1,3,6)]),(11,[(0,0,1),(0,3,4)]),(1,[(0,1,2),(0,3,4),(1,1,4)]),(0,[(0,3,4),(0,2,5)]),(1,[(0,1,2),(0,3,4)]),(1,[(0,1,2),(0,3,4),(1,5,6)]),(0,[(0,3,4),(1,1,3)]),(23,[]),(24,[]),(0,[(0,3,4),(1,2,5),(0,0,6)]),(0,[(0,3,4),(1,2,5)]),(11,[(1,0,2),(0,0,2),(0,3,5)]),(11,[(0,0,2),(0,3,4)]),(0,[(0,3,4),(0,1,5),(1,1,3)]),(18,[(1,0,1),(0,1,3)]),(0,[(0,3,4),(1,1,3),(0,1,5),(2,6,7)]),(0,[(0,3,4),(0,1,5)]),(1,[(0,1,2),(0,4,5)]),(1,[(0,1,2),(1,4,5)]),(0,[(0,3,4),(1,1,5)]),(2,[(0,0,4),(1,3,5)]),(2,[(1,3,4),(0,0,1)]),(25,[(1,0,3),(0,2,4)]),(25,[(1,0,3)]),(2,[(1,3,4),(0,2,4),(0,0,4)]),(26,[]),(2,[(1,3,4),(0,2,5),(0,0,4)]),(0,[(0,3,4),(0,0,1)]),(2,[(1,3,4),(0,0,4),(0,2,6)]),(27,[]),(2,[(1,3,4),(0,0,5)]),(0,[(0,3,4),(0,0,1),(1,3,6)]),(25,[(3,0,3)]),(28,[(3,0,2)]),(2,[(3,3,4),(0,0,3)]),(11,[(0,0,3)]),(2,[(3,0,3)]),(11,[(0,0,3),(1,0,2)]),(11,[(2,0,2),(0,0,3)]),(0,[(0,3,4),(0,1,3),(1,1,3)]),(0,[(0,3,4),(0,1,3)]),(2,[(3,3,4),(0,0,1)]),(2,[(3,3,4),(0,2,4)]),(2,[(3,3,4),(0,0,2)]),(2,[(3,3,4),(0,0,4)]),(2,[(3,3,4)]),(0,[(0,3,4),(0,1,2),(1,1,3)]),(2,[(3,3,4),(0,1,4),(0,2,4)]),(2,[(3,3,4),(0,1,4)]),(29,[(3,1,2)]),(1,[(0,1,2),(0,0,3),(1,1,4)]),(1,[(0,1,2),(0,0,3),(1,1,4),(1,6,7)]),(28,[(3,0,2),(1,1,3)]),(19,[(0,0,1),(1,0,3)]),(1,[(2,3,4),(0,1,2),(1,1,4)]),(1,[(1,1,4),(0,1,2),(2,5,6)]),(2,[(3,3,4),(2,0,3)]),(0,[(0,3,4),(0,1,2),(1,3,6)]),(0,[(0,3,4),(0,1,2)]),(0,[(0,3,4),(1,1,2)]),(1,[(0,0,3),(0,1,2),(1,5,6)]),(1,[(0,1,2),(0,0,3),(1,1,6)]),(1,[(0,1,2),(0,0,3),(1,4,6)]),(1,[(0,1,2),(0,0,3)]),(1,[(0,0,3),(1,1,5),(0,1,2),(3,5,7)]),(27,[(0,0,2)]),(2,[(0,0,4),(2,3,5),(0,2,5)]),(2,[(0,0,4),(2,3,5)]),(1,[(0,1,2),(0,3,4),(1,1,6)]),(2,[(2,0,3),(0,4,5)]),(30,[(0,2,3)]),(1,[(2,3,4),(0,1,2)]),(2,[(0,0,4)]),(2,[(0,3,4)]),(0,[(0,1,3)]),(0,[(0,1,3),(1,1,3)]),(2,[(0,3,4),(1,3,4)]),(2,[(0,3,4),(0,0,1),(1,3,4)]),(2,[(0,3,4),(0,0,1)]),(0,[(0,1,3),(0,0,2)]),(2,[(0,3,4),(0,0,1),(0,2,4)]),(11,[(0,0,2)]),(2,[(0,3,4),(0,2,4)]),(2,[(0,3,4),(0,2,4),(2,0,6)]),(2,[(0,3,4),(0,0,2)]),(0,[(1,1,3)]),(0,[(0,0,3)]),(1,[(1,1,4)]),(2,[(0,1,4),(1,3,4)]),(0,[(0,1,2),(1,1,3)]),(2,[(0,1,4),(0,2,4),(1,3,4)]),(0,[(0,1,2)]),(0,[(1,1,2)]),(0,[(0,0,1),(1,1,3)]),(8,[(1,1,4)]),(2,[(1,3,4),(0,1,5)]),(1,[(0,0,3),(1,1,4)]),(0,[(0,0,2)]),(0,[(0,0,2),(1,1,3)]),(2,[(0,0,1),(1,3,4),(1,5,6)]),(1,[(0,0,3),(1,1,4),(1,5,6)]),(2,[(0,0,1),(0,2,4),(1,3,4)]),(0,[(0,0,2),(1,1,3),(0,4,6)]),(11,[(1,0,2),(0,3,4)]),(11,[(1,0,2)]),(2,[(0,0,1),(1,3,4),(0,2,6)]),(11,[(2,0,2)]),(2,[(0,0,1),(1,3,4),(0,0,6)]),(2,[(0,0,1),(1,3,4),(0,0,6),(0,2,7)]),(19,[(1,0,3)]),(2,[(0,2,4),(1,3,4)]),(0,[(1,1,3),(0,4,5)]),(2,[(0,0,4),(3,2,5),(1,3,4)]),(2,[(1,3,4),(0,2,4),(2,0,6)]),(2,[(1,3,4),(0,2,5)]),(2,[(0,0,4),(1,3,4),(3,2,4),(2,0,7)]),(31,[]),(1,[(0,3,4),(1,1,4)]),(0,[(0,0,1)]),(1,[(2,3,4),(1,1,4)]),(2,[(0,0,4),(3,2,5),(1,3,4),(3,6,7)]),(2,[(0,0,3),(1,4,5)]),(1,[(1,1,4),(0,3,5)]),(2,[(1,3,4),(0,0,5),(0,2,6)]),(11,[(0,0,2),(1,0,2)]),(11,[(0,2,3),(1,0,2)]),(2,[(0,0,3)]),(11,[]),(2,[(0,0,3),(0,0,1)]),(2,[(0,0,3),(0,0,1),(0,0,2)]),(2,[(0,0,3),(0,0,1),(0,0,4)]),(2,[(0,0,3),(0,2,4)]),(2,[(0,0,3),(0,0,2)]),(2,[(0,0,3),(0,0,4)]),(2,[(1,0,3)]),(2,[(1,0,3),(0,1,5)]),(25,[]),(2,[(0,1,4),(1,3,5)]),(0,[(0,1,2),(1,3,5),(0,4,6)]),(2,[(0,2,4),(0,1,4),(1,3,6)]),(0,[(0,1,2),(1,3,5)]),(2,[(0,1,4)]),(2,[(0,1,4),(0,2,4)]),(11,[(0,1,2)]),(2,[(0,1,4),(0,0,2)]),(3,[(2,1,2),(0,2,4)]),(3,[(2,1,2)]),(0,[(1,1,2),(0,3,5)]),(2,[(1,1,4)]),(2,[(1,1,4),(0,0,1),(0,2,4)]),(2,[(1,1,4),(0,0,1)]),(2,[(0,2,4),(1,1,4)]),(11,[(1,1,2)]),(2,[(1,1,4),(0,2,4),(2,0,6)]),(2,[(0,0,4),(1,1,4)]),(2,[(1,1,4),(0,0,5)]),(2,[(0,0,1),(1,3,5)]),(2,[(0,2,4),(0,0,1),(1,3,6)]),(2,[(0,0,1)]),(2,[(0,0,1),(1,4,5)]),(2,[(0,0,2),(0,0,1),(1,4,6)]),(2,[(0,0,1),(0,2,4)]),(2,[(0,0,1),(1,3,5),(0,0,2)]),(2,[(0,0,1),(0,2,4),(1,4,5)]),(2,[(0,0,1),(1,4,5),(0,2,6)]),(1,[(0,3,4),(0,0,3)]),(2,[(0,2,4)]),(2,[(0,2,4),(0,0,4)]),(2,[(0,2,4),(0,0,4),(1,3,6)]),(2,[(0,0,4),(3,2,5)]),(2,[(0,2,4),(2,0,5)]),(2,[(0,0,2)]),(2,[(0,0,4),(3,2,4),(2,0,6)]),(1,[(0,3,4)]),(2,[(0,0,4),(0,3,5),(0,2,5)]),(2,[(0,0,4),(0,3,5)]),(1,[(0,3,4),(1,1,5)]),(2,[(0,0,4),(0,2,5),(1,3,5)]),(30,[]),(2,[(0,0,4),(0,2,5)]),(2,[(0,0,4),(2,0,4),(0,2,5)]),(1,[(2,3,4),(0,3,4)]),(1,[(0,3,4),(2,1,5)]),(2,[(0,0,4),(2,0,4)]),(19,[(0,2,3)]),(32,[]),(2,[(0,0,4),(3,3,5)]),(2,[(0,0,4),(3,1,5)]),(1,[(2,3,4)]),(11,[(0,1,3)]),(11,[(0,2,3)])]
set_option maxRecDepth 16384 in
def Zks : List Zad := ZAZ.map (ZK true ZlO)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zkz : ∀ x ∈ Zks, Zco true stop_R stop_T x := Zt ZqM (by decide +kernel)
set_option maxRecDepth 16384 in
def Zzk : List Nat := [3319,3707,1373,64,2633,1024,2811,2468,3323,3644,3771,1332,2178,73,2404,2421,3709,1951,1934,3673,454,3624,1527,2649,15647427,15705688,8228144,7189154,16180033,14634729,6656577,16712257,15705681,2900112,13834274,14052656]
set_option maxRecDepth 16384 in
def Zzl : List Nat := [2363440,13713985,15635009,6722113,15607856,15700545,2896018,15701714,2363425,14313729,7691617,13768745,14030889,14045761,14364386,13697601,13767233,14302969,15643362,16425537,14562018,15635041,7720240,3961250,7728432,14314800,8252720,6655280,14297104,14559280,2896001,6787649,13830177,13830145,7691633,14047522,15701586,15701594,14513882,14497498,16441921,14297121,14297089,7687521,15958593,16494321,16421441,15897153,15701569,14630649,14561857,13963841,14029377,13980225,14062145,14364409,2896449,16178480,6623809,7184961,7717441,14581040,3052097,7770689,8224097,16494305,14430352,15643369,15701609,14030864,13982992,14030849]
set_option maxRecDepth 16384 in
def Zh : List (List Nat) := [[18,10,29,12,36,1048705,23,3,9,25,51,49,116,33,31,13],[24,20,0,41,1048706,15,47,101,128,16,1048703,130,48,26,2,1048707],[22,99,122,44,8,220,75,1048708,197,64,1,57,2716,1048709,60,55],[14,30,11,1048710,35,39,229,61,1048711,1048702,1048712,118,1048700,1048699,3657,196],[1048701,28,121,245,100,1048714,32,120,40,211,1048715,187,131,1048713,178,59],[3343,7,1048720,34,2197,3899,88,2400,1048716,1048717,74,190,45,3591,1048704,43],[1237,126,113,199,186,95,125,1048695,3379,1048718,1048721,1048724,70,97,1048719,167],[46,4958,83,3277,3609,2732,953,52,3934,2384,117,79,179,1048742,1048696,1048722],[195,3341,3655,1048726,4112,204,1048698,1048697,1048693,1048728,17,66,158,72,1048727,1048745],[5272,165,5286,1267,3047,1048744,1048738,109,1374,3567,1954,191,3835,21,1048729,1048683],[3620,123,114,38,935,4,2908,1048670,124,1865,1048725,1372,2268,905,1048694,1048757],[1048723,1048731,1048743,96,1048734,92,3001,1048691,71,4064,3325,1048680,1048741,106,1058,923],[5289,89,266,3023,2227,27,50,1048748,1048730,1048687,159,3405,1048737,1048662,1048733,1048740],[174,68,2325,142,623,1048749,1048681,210,1048654,3720,5270,5277,112,1048692,1048652,1048732],[1048678,1048669,1048791,1048667,2978,1048676,1048686,172,1048768,1048671,160,1048629,1048739,203,518,1048746],[1048685,1048771,1048665,1048675,3078,1048823,1048688,4956,3585,1048689,1048781,1048644,1048790,2455,3503,115],[94,208,1048690,105,1048765,205,1048787,1048682,1048761,6,2567]]
lemma capStep {D D' : List Zj} (hD : Zd Zg D) (hs : List Nat) (h : ZdE Zg Zks D Zzl Zzk D' hs = true) : Zd Zg D' := ZjR ZvQ ZvR Zkz hD D' hs h
set_option maxRecDepth 16384 in
def Ze : List (List Nat) := [[w3,w0,w2,w1,w4,w6,w5,w7,w8,w9,w10,w11,w12,w13,w14,w16],[w17,w18,w20,w19,w15,w22,w23,w25,w26,w28,w29,w30,w24,w31,w34,w27],[w35,w33,w36,w37,w38,w40,w39,w41,w43,w45,w47,w48,w49,w50,w51,w52],[w55,w57,w61,w63,w60,w62,w59,w65,w64,w68,w67,w66,w69,w72,w76,w75],[w74,w79,w80,w78,w85,w83,w84,w82,w87,w91,w90,w96,w95,w89,w103,w100],[w101,w102,w99,w98,w104,w119,w117,w118,w115,w110,w114,w116,w111,w112,w113,w109],[w127,w126,w125,w133,w131,w134,w135,w136,w108,w132,w150,w154,w152,w153,w148,w151],[w143,w149,w145,w146,w144,w147,w141,w142,w175,w171,w174,w173,w168,w170,w172,w167],[w169,w165,w166,w164,w160,w162,w163,w161,w159,w158,w204,w203,w205,w206,w198,w202],[w199,w200,w201,w197,w190,w191,w195,w193,w189,w194,w196,w192,w188,w272,w270,w271],[w273,w274,w256,w258,w259,w257,w261,w262,w260,w264,w265,w266,w268,w250,w255,w251],[w252,w253,w263,w254,w267,w269,w249,w241,w242,w248,w243,w244,w247,w245,w239,w240],[w246,0xf0f0f5ff00000000,0xf0f0aa00ffffaa00,0x70f77ffffffffff,0x11330022ffffaaaa,0x55ffaaaaaaaaaaaa,0xaa0055ff55ff55ff,0x555555ff55ff,0xf0f0f5f500000000,0xf0f0f5fff5fff5ff,0xf0f0f5ffffffffff,0x77ff77ff77ff,0x77ffffffffff,0xaaaa00aaaaaa,0xaa00ff00aa00aa00,0xf0f0fafaaaaaaaaa],[0xddffcccc55ff0000,0xffffaa00,0x88008800ff00ff00,0xaa000000ff00ff00,0xffffaa00ffffffff,0xffffaa00ffffff00,0xff00aa00ff00ff00,0xaa00ff00ff00ff00,0x11110000ffff0000,0x111155553333ffff,0x11115555ffffffff,0x55550000ffffaaaa,0x55ff000000000000,0xffff880000000000,0xffff880088008800,0xffffaaaaaa00aa00],[0xcccc0000eeeeaaaa,0xff00ee00ff00aa00,0xcccccccccc008800,0x88888888ffffffff,0xffffaaaaffffffff,0xcccccccc88880000,0xaaaa8888aaaa0000,0xeeeeaaaa00000000,0xeeeeaaaacccc0000,0xeeeeeeeeeeee0000,0xffffffffff00aa00,0xffff888888888888,0xffffaaaacccc8888,0xffffaaaaffff8888,0xffffccccaaaa8888,0xffffffffaaaa0000],[0xaaaaaaaa88888888]]
def Zwc : List Zj := Zm Ze 256 4 [0x4200c3de4]
set_option maxHeartbeats 0 in
lemma Zwd : Zd Zg Zwc := capStep (ZdU Zg) (Zl 284 0 0 (Zb Zh 2 (unW 0xc7bdf2d9df 1))) (by decide +kernel)
def Zwe : List Zj := Zm Ze 256 5 [0x849e81845,0x2c900c1895,0x8900c1895,0x20900c1895,0x2d140c18ad,0x2090241831,0x679141831,0x227c900c31,0x2280900c31,0x4080c103de4,0x4200c19e5,0x421ec0c3d,0x43824193d,0x4480c1a85,0x4c08168819]
set_option maxHeartbeats 0 in
lemma Zau : Zd Zg Zwe := capStep Zwd (Zl 284 1 0 (Zb Zh 11 (unW 0x32fd7bdf32f6e1df3d9df32f635df3d9df3d9dfd111ef3d9df 4))) (by decide +kernel)
def ZhM : List Zj := Zm Ze 256 6 [0xfc0834241829,0xfc2c14241829,0x14409400c1829,0x8e024101869,0x83424101869,0x2008e0241869,0x200834241869,0x202c14241869,0x840e0241069,0x84034241069,0x4081411f0f9,0x9f424101909,0x83424101909,0xb080c101909,0x420480c1959]
set_option maxHeartbeats 0 in
lemma ZoC : Zd Zg ZhM := capStep Zau (Zl 284 15 0 (Zb Zh 5 (unW 0x7c24cfb69dfb69df 1))) (by decide +kernel)
def ZhN : List Zj := Zm Ze 256 6 [0x8480c18ac45,0x8340c18ac45,0x8900c183045,0x4081419f045,0x4081419ac45,0x46c480c1845,0x420480c1845,0x409f80c1845,0x82c900c1845,0x82c15e81845,0x40849481845,0x408140e2c45,0x81c49e81045,0x2c140c18ac95,0x4a40c183095]
set_option maxHeartbeats 0 in
lemma ZoD : Zd Zg ZhN := capStep Zau (Zl 284 15 0 (Zb Zh 9 (unW 0xb211efb2ddf1b9df0e32f1e9dfa2f7c7c 3))) (by decide +kernel)
def ZhO : List Zj := Zm Ze 256 6 [0x420480c1895,0x420380c1895,0x42ca40c1895,0x408a40c1895,0x420a40c1895,0x2c1c900c1095,0x81c900c1095,0x201c900c1095,0x408142419fd,0x408140c19fd,0x20480c1830ad,0x20340c1830ad,0x202ca40c18ad,0x2c1d140c10ad,0x4228c0c1931]
set_option maxHeartbeats 0 in
lemma ZoE : Zd Zg ZhO := capStep Zau (Zl 284 15 0 (Zb Zh 14 (unW 0x11f1e9df32f5b2ddfa2fb2ddfa2f1e9df55ed0e5 3))) (by decide +kernel)
def ZhP : List Zj := Zm Ze 256 6 [0x420140e3031,0x4201419f031,0x89024101831,0x70c0c101831,0x5140c101831,0x6c900c101831,0x20900c101831,0x4140e901831,0x204c14241831,0x4fc14241831,0x420a4241831,0x409f80c1831,0x40a940c1831,0x42d140c1831,0x409140c1831]
set_option maxHeartbeats 0 in
lemma ZoF : Zd Zg ZhP := capStep Zau (Zl 284 15 0 (Zb Zh 11 (unW 0xfb32f11f1e9df21e9df7ca2f7c2d15f 2))) (by decide +kernel)
def ZhQ : List Zj := Zm Ze 256 6 [0x421140c1831,0x5140c1831,0x202c900c1831,0x5008900c1831,0x2008900c1831,0x20900c1831,0x420900c1831,0x42016981831,0x408169c1831,0x42015481831,0x42016a01831,0x420140e2c31,0x201c90241031,0x441140c1031,0xa7c900c1031]
set_option maxHeartbeats 0 in
lemma ZoG : Zd Zg ZhQ := capStep Zau (Zl 284 15 0 (Zb Zh 19 (unW 0x9b7ca2f32f1e9df6e9df50f1e9df2d1e9df5b211ef5a2f7c20f11f8d11f 4))) (by decide +kernel)
def ZhR : List Zj := Zm Ze 256 6 [0xa80900c1031,0x8b0900c1031,0x840900c1031,0x2040900c1031,0x41e79141031,0x201ea4900c31,0x420080c1a35,0x4080c101b11,0x4080c1019e5,0x834241018c9,0x8345c2418c9,0x834c02410c9,0x408140c1b15,0x420380c1a01,0x8345c241879]
set_option maxHeartbeats 0 in
lemma ZoH : Zd Zg ZhR := capStep Zau (Zl 284 15 0 (Zb Zh 13 (unW 0xda5dffb4c0e4f1df51e9dfb211efeda2f1e9dffd7c 3))) (by decide +kernel)
def ZhS : List Zj := Zm Ze 256 6 [0x200834241879,0x202c14241879,0x81c36a81079,0x408140c1aad,0x42c140c1a39,0x41c480c1239,0x420480c1919,0x420380c850d,0x4c081424190d,0x4089ab0190d,0x420480d1c3d,0x4203824843d,0x200834249c3d,0x202c14249c3d,0x409ec0c103d]
set_option maxHeartbeats 0 in
lemma ZoI : Zd Zg ZhS := capStep Zau (Zl 284 15 0 (Zb Zh 10 (unW 0xed50fb2fb2fb8bdfb8bdfe2f0eb8ddffdadf 3))) (by decide +kernel)
def ZhT : List Zj := Zm Ze 256 6 [0x40ab40c103d,0x42009b00c3d,0x200834241901,0x202c14241901,0x4081424193d,0x408380c193d,0x420380c193d,0x4380c193d,0x408980c193d,0x408340c193d,0x42c140c193d,0x408140c1b19,0x42c140c1a85,0x42038241911,0x420480c19b5]
set_option maxHeartbeats 0 in
lemma ZoJ : Zd Zg ZhT := capStep Zau (Zl 284 15 0 (Zb Zh 25 (unW 0x5fb5f9cdfc60dff9cdfc60df435df8b435dfc60df32fb60df6e9dfc211ef6f1dfb60df6e9df435df5435dfb2fb2ff0fb8bdf 7))) (by decide +kernel)
def ZhU : List Zj := Zm Ze 256 6 [0x42060140d5d,0x4206014715d,0x420a00c1885,0x42060b80d61,0x42060147161,0x408140c131d,0x420a00c5419,0x8c0814e81019,0x8c08a00c1019,0x420a00c5819,0x420380ce819,0x408a0cc0c19,0x421b8480c19,0x421ec0c1a,0x42008168819]
set_option maxHeartbeats 0 in
lemma ZoK : Zd Zg ZhU := capStep Zau (Zl 284 15 0 (Zb Zh 14 (unW 0xcc190dffbf0f4f1df62f8bf1bdf462adf860dfb89df860df860df 4))) (by decide +kernel)
def ZhV : List Zj := Zm Ze 256 6 [0x408385d8419,0x4fc08158419,0x408a1640c11]
set_option maxHeartbeats 0 in
lemma ZoL : Zd Zg ZhV := capStep Zau (Zl 284 15 0 (Zb Zh 1 (unW 2207 1))) (by decide +kernel)
set_option maxRecDepth 16384 in
def Zwf : List Zj := (((ZhM ++ ZhN) ++ (ZhO ++ (ZhP ++ ZhQ))) ++ ((ZhR ++ ZhS) ++ (ZhT ++ (ZhU ++ ZhV))))
set_option maxRecDepth 16384 in
lemma Zx : Zd Zg Zwf := (Za (Za (Za ZoC ZoD) (Za ZoE (Za ZoF ZoG))) (Za (Za ZoH ZoI) (Za ZoJ (Za ZoK ZoL))))
def ZhW : List Zj := Zm Ze 256 7 [0x42008140cbd69,0x42008140c8569,0xc42008140cbc29,0x42008140d5c29,0x4200814715c29,0x420380c188429,0xc42008140c8429,0x42008140d6029,0x42060140d6029,0x420380c541829,0x8c081458101829,0x8345c24101829,0x8348824101829,0x6c083424101829,0x20083424101829]
set_option maxHeartbeats 0 in
lemma ZoM : Zd Zg ZhW := capStep Zx (Zl 284 138 0 (Zb Zh 30 (unW 0x4d22b4d2bfe5df228e9df223da9bdf54c860dffb9b860df7c4860df860df58b58f0001ffd50df860dfd50df 6))) (by decide +kernel)
def ZhX : List Zj := Zm Ze 256 7 [0x7c083424101829,0x74083424101829,0x6c2c1424101829,0x202c1424101829,0x7c2c1424101829,0xf4081424101829,0xe4081424101829,0x4c081424101829,0x8c081424101829,0x834a80c101829,0x8c08380c101829,0x8c09400c101829,0x8c08340c101829,0x7c08340c101829,0x7c2c140c101829]
set_option maxHeartbeats 0 in
lemma ZoN : Zd Zg ZhX := capStep Zx (Zl 284 138 0 (Zb Zh 26 (unW 0xd2a5bdf2c22c4d200001ffff0001ff22c8c4d4d2b4d4d522b2b24d4da5bdf32f 5))) (by decide +kernel)
def ZhY : List Zj := Zm Ze 256 7 [0x40a040c101829,0x420380c581829,0x2008340c241829,0x202c140c241829,0x8345c241829,0x82c145c241829,0x200834241829,0x50082c14241829,0x20082c14241829,0x202c14241829,0x204c0814241829,0x4fc0814241829,0x40838cc0c1829,0x8345c0c1829,0x82c145c0c1829]
set_option maxHeartbeats 0 in
lemma ZoO : Zd Zg ZhY := capStep Zx (Zl 284 138 0 (Zb Zh 49 (unW 0x3d0d3d2c42f3d2c3d22c3d8cf91df5fb2b0c2b0c0c50e2b0c0c2b0e0cfb0c0e2b3d53dc11df42f3d3d20e3d0d2cfbe91df5cf99f8b 7))) (by decide +kernel)
def ZhZ : List Zj := Zm Ze 256 7 [0x8c2008140c1829,0x1448c08140c1829,0x81c345c245429,0x81c345c0c5429,0x8345cc0241029,0x834c0241029,0x82c14c0241029,0x834ec241029,0x81c3590241029,0x81c3520241029,0x81c356c241029,0x84034241029,0x20084034241029,0xfc081c34241029,0x82cb014241029]
set_option maxHeartbeats 0 in
lemma ZoP : Zd Zg ZhZ := capStep Zx (Zl 284 138 0 (Zb Zh 27 (unW 0x40f20ed654f2b254f54f0e2aa0e20e25f0e242f22009ba9bdf 4))) (by decide +kernel)
def Zia : List Zj := Zm Ze 256 7 [0x82c4014241029,0x202c4014241029,0x4c084014241029,0xfc2c1c14241029,0x40839640c1029,0x81c356c0c1029,0x144081d400c1029,0x170081c340c1029,0x40814581018d1,0x40814241018d1,0x408380c1018d1,0x409400c1018d1,0x408340c1018d1,0x42008140c18d1,0x54408140c18d1]
set_option maxHeartbeats 0 in
lemma ZoQ : Zd Zg Zia := capStep Zx (Zl 284 138 0 (Zb Zh 21 (unW 0x1a9bdf26b8c8b2a9bdf8a11ef00e11df005a1df5654f2b254f 4))) (by decide +kernel)
def Zib : List Zj := Zm Ze 256 7 [0x42008140c1b21,0x4c081424101869,0x4081424101869,0x408380c101869,0x408e00c101869,0x408340c101869,0xc408140c101869,0x409bc0c101869,0x204c0814241869,0x4200814241869,0x42008380c1869,0x42008e00c1869,0x42008340c1869,0x4202c140c1869,0xc42008140c1869]
set_option maxHeartbeats 0 in
lemma ZoR : Zd Zg Zib := capStep Zx (Zl 284 138 0 (Zb Zh 23 (unW 0x3bf53bf53bfed60adf7c5fb9b52b2c53bffb3bf60adf7c54c2b 4))) (by decide +kernel)
def Zic : List Zj := Zm Ze 256 7 [0x422b8140c1869,0x42009bc0c1869,0x81ce0241069,0x20081ce0241069,0x81c34241069,0x20081c34241069,0x4c084014241069,0x4084014241069,0x202c1c14241069,0x40840380c1069,0x40840e00c1069,0x40840340c1069,0x81f240c1069,0x40841bc0c1069,0x408140c10bcf9]
set_option maxHeartbeats 0 in
lemma ZoS : Zd Zg Zic := capStep Zx (Zl 284 138 0 (Zb Zh 39 (unW 0x260df2c02c000f2c557ced65fb4c09b60010f0264c9b60f0e04c09c0df60f2c0c7c0d2b7c 5))) (by decide +kernel)
def Zid : List Zj := Zm Ze 256 7 [0x408140c111cf9,0x408140c1084f9,0x408140c109cf9,0x40814241018f9,0x408480c1018f9,0x408380c1018f9,0x40abc0c1018f9,0x408340c1018f9,0x40b280c1018f9,0x4202c140c18f9,0x42008140c18f9,0x408140c11c0f9,0xf4081424101909,0x4081424101909,0x408380c101909]
set_option maxHeartbeats 0 in
lemma ZoT : Zd Zg Zid := capStep Zx (Zl 284 138 0 (Zb Zh 23 (unW 0xf8b5251bffddfb1ddfd00001ff72fa1ddf2a1ddf27c0e00fffddfffddfb2fa1ddfa1ddfdf0001ff 6))) (by decide +kernel)
def Zie : List Zj := Zm Ze 256 7 [0x409f40c101909,0x409880c101909,0x408340c101909,0xc408140c101909,0x40b2c0c101909,0x45008140c1909,0x408140c101a3d,0x408140c101b31,0x408140c101b35,0x420140c183159,0x408480c101959,0x4202c140c1959,0x45008140c1959,0x408140c11c159,0x408140c193339]
set_option maxHeartbeats 0 in
lemma ZoU : Zd Zg Zie := capStep Zx (Zl 284 138 0 (Zb Zh 20 (unW 0x7c2b1aadf90f132fb40001ff1aadfa2f6b0001ff1e157c156b8bf0f4cf 4))) (by decide +kernel)
def Zif : List Zj := Zm Ze 256 7 [0x408140c199445,0x82c140c18ac45,0x408140c18ac45,0x81c480c10ac45,0x81c340c10ac45,0x4081424183045,0x408480c183045,0x408380c183045,0x408340c183045,0x46c140c183045,0x420140c183045,0x40a080c183045,0x408a40c183045,0x4081548183045,0x81c900c103045]
set_option maxHeartbeats 0 in
lemma ZoV : Zd Zg Zif := capStep Zx (Zl 284 138 0 (Zb Zh 45 (unW 0x3afc5adf168df6cfa7c4b0001ff3af11fc5adfa2f7ca2f7ca2f47f7cab750001ff7c2b7cf3f4bf750001ff7c70f2af15f2b4b0001ff57cafb7ca37f7cf0f33f1c2adf7c172df 9))) (by decide +kernel)
def Zef : List Zj := Zm Ze 256 7 [0x4081c1411ac45,0x4081c15ac45,0x408140dc01845,0x408480c101845,0x408140dc41845,0x408140d041845,0x4082c14241845,0x40814241845,0x4082c480c1845,0x408480c1845,0x4082c380c1845,0x408380c1845,0x4082c340c1845,0x408340c1845,0x46c2c140c1845]
set_option maxHeartbeats 0 in
lemma ZlP : Zd Zg Zef := capStep Zx (Zl 284 138 0 (Zb Zh 38 (unW 0x32f9a11efb6f11f26b11f0e6b1e11f1e8b11f9a11ef11f11ffb11ffb50f8d211fb6f1e211fed4cfb0e00d611dfa0d57f 6))) (by decide +kernel)
def Zeg : List Zj := Zm Ze 256 7 [0x4202c140c1845,0x4e408140c1845,0x45008140c1845,0x4082e080c1845,0x4082ca40c1845,0x4082c15481845,0x4201c480c1045,0x4081df80c1045,0x82c1c900c1045,0x82c1c15e81045,0x4081c49481045,0x4081c140ec045,0x2c1c140c10ac95,0x42c140c183095,0x408140c183095]
set_option maxHeartbeats 0 in
lemma ZlQ : Zd Zg Zeg := capStep Zx (Zl 284 138 0 (Zb Zh 30 (unW 0x11f2dab11f10fccab6addf5c2adf109bed4c505510f559b0e11f111f111ff6f 4))) (by decide +kernel)
def Zeh : List Zj := Zm Ze 256 7 [0x420140c183095,0x4140c183095,0x41ca40c103095,0x4082c140c1895,0x4202c140c1895,0x42c140c1895,0x42008140c1895,0x408140c1895,0x420140c1895,0x4201c480c1095,0x4201c380c1095,0x42c1ca40c1095,0x4081ca40c1095,0x4201ca40c1095,0x420140c183195]
set_option maxHeartbeats 0 in
lemma ZlR : Zd Zg Zeh := capStep Zx (Zl 284 138 0 (Zb Zh 56 (unW 0xc1bdfa2fc5adf4ced4ced4c56cddf56cddffb22b6f0d2b6f1e2b6f11f2b6f1e211f5c2bdf2b6f11f2b6f1e211f511f11f6a11ef32f0e2b6fb6f20fb6faa11ef0e211fc50001ffa2f6c0001ff 10))) (by decide +kernel)
def Zei : List Zj := Zm Ze 256 7 [0x4081c142411fd,0x4081c140c11fd,0x4081c1410820d,0x408140c101a0d,0x4081c1458120d,0x8480c101830ad,0x8340c101830ad,0x202c140c1830ad,0x420140c1830ad,0x201c480c1030ad,0x201c340c1030ad,0x82ca40c1018ad,0x202c1ca40c10ad,0x4212c140c1929,0x61008140c1929]
set_option maxHeartbeats 0 in
lemma ZlS : Zd Zg Zei := capStep Zx (Zl 284 138 0 (Zb Zh 41 (unW 0x2b10c2532fba11ef556addf6cffb6addf6cf260001ff2390dfa2ff90001ffd1f7cf5abc2adf36f6addf08f23f36f6addf08f23f0d8e1df1f28df8e1df5024f0 8))) (by decide +kernel)
def Zej : List Zj := Zm Ze 256 7 [0x42008140c1929,0x420140c1929,0x46c140c101931,0x420140c101931,0x40a8c0c101931,0x4214c140c1931,0x45008140c1931,0x42008140c1931,0x420140c1931,0x420140c18bc31,0x408140dca3031,0x408140c123031,0x408141019f031,0x420140c188031,0x408140c19c831]
set_option maxHeartbeats 0 in
lemma ZlT : Zd Zg Zej := capStep Zx (Zl 284 138 0 (Zb Zh 40 (unW 0xab8a11ef14af560001ff90f32f8a11ef158a11ef199f17cdfa2fc2bdf2b0c2b3f2df2232f0c22b0c2d0fc8f7c2b2b12fda11ef2ca11ef290df0c2 8))) (by decide +kernel)
def Zek : List Zj := Zm Ze 256 7 [0x4201c140dc831,0x408141019ac31,0x420140c191c31,0x420140c188431,0x420140c189c31,0x420140dc01831,0x420140cd41831,0x420140c541831,0x420140c641831,0x46c1424101831,0x4201424101831,0x47c1424101831,0x408a424101831,0x46c480c101831,0x420480c101831]
set_option maxHeartbeats 0 in
lemma ZlU : Zd Zg Zek := capStep Zx (Zl 284 138 0 (Zb Zh 21 (unW 0x570f560001ff34fd0f515ffdb6f22b2267faa11ef1aadffe9df0d5afa9fd1bdf 4))) (by decide +kernel)
def Zel : List Zj := Zm Ze 256 7 [0x46c380c101831,0x420380c101831,0x46d880c101831,0x46c340c101831,0x420340c101831,0x5cc140c101831,0x4d8140c101831,0x5d0140c101831,0x4b4140c101831,0x47c140c101831,0x82c900c101831,0x8900c101831,0x408900c101831,0x46ca40c101831,0x420a40c101831]
set_option maxHeartbeats 0 in
lemma ZlV : Zd Zg Zel := capStep Zx (Zl 284 138 0 (Zb Zh 44 (unW 0x9bfbc5adf7c9b5a2f7cdb5bf57cdb5e1f5760001ffab0001ff6a11ef7c7c350001ff00ffba5f35f0db6fab1ab1ab1ab16b2b6b770df8b8bf3f8b 8))) (by decide +kernel)
def Zem : List Zj := Zm Ze 256 7 [0x4081698101831,0x4081548101831,0x420140d041831,0x420140c581831,0x420140d241831,0x420140c241831,0x408145c241831,0x4202c14241831,0x4500814241831,0x4200814241831,0x42014241831,0x42016140c1831,0x42014dc0c1831,0x40815980c1831,0x40814cc0c1831]
set_option maxHeartbeats 0 in
lemma ZlW : Zd Zg Zem := capStep Zx (Zl 284 138 0 (Zb Zh 29 (unW 0xab2ab199fdd34fb6fc1bdffb2b0cfb2250c22b20c271f160001ff0d9b16bf1 4))) (by decide +kernel)
def Zen : List Zj := Zm Ze 256 7 [0x408145c0c1831,0x4202c480c1831,0x45008480c1831,0x42008480c1831,0x420480c1831,0x4202c380c1831,0x45008380c1831,0x42008380c1831,0x420380c1831,0x450099c0c1831,0x4202c980c1831,0x42008980c1831,0x420980c1831,0x4202c340c1831,0x45008340c1831]
set_option maxHeartbeats 0 in
lemma ZlX : Zd Zg Zen := capStep Zx (Zl 284 138 0 (Zb Zh 41 (unW 0x2b6b70f260adf0e0c0d11fa2ff3f11f70f11f0d11f70f0c0cc2f11fa2f8b11ff3f8b70f11f0e0ca0f71f11fa2f760001ff11f70f11f11f0d77f 8))) (by decide +kernel)
def Zeo : List Zj := Zm Ze 256 7 [0x42008340c1831,0x420340c1831,0x420e4140c1831,0x4506c140c1831,0x4204c140c1831,0x53420140c1831,0x47420140c1831,0x4202ca40c1831,0x45008a40c1831,0x42008a40c1831,0x420a40c1831,0x408140c133c31,0x408140c122c31,0x420140ec41031,0x41c140e901031]
set_option maxHeartbeats 0 in
lemma ZlY : Zd Zg Zeo := capStep Zx (Zl 284 138 0 (Zb Zh 53 (unW 0xdd5afb6fa9f7bf0d1fb2da2f52da2ff6f390dfc5adf2d6af2dd8f0c260001ffa2fddb4f0c7ccc71f70fa0f46f0cb6f0cb6f3bf0cd1f2ab10c20c2b0c45f22a2f70f2 9))) (by decide +kernel)
def Zep : List Zj := Zm Ze 256 7 [0x40814c0241031,0x408b014241031,0x4084014241031,0x4204014241031,0x204c1c14241031,0x4fc1c14241031,0x81c90241031,0x4201ca4241031,0x40816400c1031,0x40815640c1031,0x40814c00c1031,0x408b0480c1031,0x40840480c1031,0x42040480c1031,0x408b0380c1031]
set_option maxHeartbeats 0 in
lemma ZlZ : Zd Zg Zep := capStep Zx (Zl 284 138 0 (Zb Zh 18 (unW 0x70f6cddff2f82fe8fc5adf0e036fc4f6a11ef15f15f547f22bb6f 4))) (by decide +kernel)
def Zer : List Zj := Zm Ze 256 7 [0x40840380c1031,0x42040380c1031,0x408b19c0c1031,0x40840980c1031,0x4081df80c1031,0x4081e940c1031,0x42c1d140c1031,0x4081d140c1031,0x4201d140c1031,0x41d140c1031,0x408b0340c1031,0x40840340c1031,0x42040340c1031,0x46cb0140c1031,0x4081f400c1031]
set_option maxHeartbeats 0 in
lemma Zma : Zd Zg Zer := capStep Zx (Zl 284 138 0 (Zb Zh 18 (unW 0x2bb6f82f44fd1f5d0df08f82fe1f50533f7cf58b0001fff3f6cddf 4))) (by decide +kernel)
def Zes : List Zj := Zm Ze 256 7 [0x81ea4900c1031,0x202c1c900c1031,0x50081c900c1031,0x20081c900c1031,0x201c900c1031,0x4201c900c1031,0x408b0a40c1031,0x40840a40c1031,0x42040a40c1031,0x4081c169c1031,0x4201c15481031,0x4201c16a01031,0x408b0480c12c9,0x409b00c101a35,0x4080c101a35]
set_option maxHeartbeats 0 in
lemma Zmb : Zd Zg Zes := capStep Zx (Zl 284 138 0 (Zb Zh 56 (unW 0x28cf0f6b299f42f6b17cdf64adf6b17cdf64adf87f99f5537f2d10fa2fc5adf540fcc40f1c8d2afc5adfe1f1c6cfe2f6cf8bfba0001ffc5adf850001ff6a11ef7ce1f4af850001ff6cfe1f57c67f7bf1cb4f00d0001ffac7c 12))) (by decide +kernel)
def Zet : List Zj := Zm Ze 256 7 [0x40a040c101acd,0x4080c101acd,0x40814241018c9,0x834a80c1018c9,0x408380c1018c9,0x408340c1018c9,0x408145c2418c9,0x40814c02410c9,0x81c345c2410c9,0x81c342410c9,0x170081c340c10c9,0x408140c101ad1,0x40838241019a1,0x408380c1019a1,0x42008142419a1]
set_option maxHeartbeats 0 in
lemma Zmc : Zd Zg Zet := capStep Zx (Zl 284 138 0 (Zb Zh 35 (unW 0x89fa1bdf11e0ed0265fb065532f3bf32f2c8c4d0001ffad0b9d8b5cf187df187df8bad8b41f0b99f8b 6))) (by decide +kernel)
def Zeu : List Zj := Zm Ze 256 7 [0x42008140c19a1,0x408380c101a45,0x42008140c1a45,0x408380c101a49,0x42008140c1a49,0x408380c101a01,0x42008140c1a01,0x40838c024124d,0x81c34241079d5,0x83424101879,0x82c1424101879,0x408145c241879,0x4200814241879,0x42008380c1879,0x42008340c1879]
set_option maxHeartbeats 0 in
lemma Zmd : Zd Zg Zeu := capStep Zx (Zl 284 138 0 (Zb Zh 24 (unW 0x3bffb55eddb5db5fa11ef50fdb2ea11ef2fefdfcc32f4547af8b89f 4))) (by decide +kernel)
def Zev : List Zj := Zm Ze 256 7 [0x4202c140c1879,0x81c345c241079,0xb4081c34241079,0x20081c34241079,0x7c081c34241079,0x202c1c14241079,0x7c081c340c1079,0x4081c16a81079,0x4081c140c12ad,0x42c1c140c1239,0x408480c101919,0x4202c140c1919,0x45008140c1919,0x4201c480c1119,0x408980c183d0d]
set_option maxHeartbeats 0 in
lemma Zme : Zd Zg Zev := capStep Zx (Zl 284 138 0 (Zb Zh 35 (unW 0x8e1df59ba1bdf50f9bed511f5a1bdf5a1bdf5050b11efa5bdf0a5bdf5b2f0a5bdf205b2f02edf2cdfcb3bfbd0001ff 6))) (by decide +kernel)
def Zew : List Zj := Zm Ze 256 7 [0x42008140c850d,0x42008140c9d0d,0x420081424190d,0x42008380c190d,0x408980c190d,0x42008340c190d,0x4202c140c190d,0x44c08140c190d,0x4200816b0190d,0x42008140c1ad5,0x408140c1ad5,0x42008340cbc3d,0x4202c140cbc3d,0x408480c111c3d,0x4202c140d1c3d]
set_option maxHeartbeats 0 in
lemma Zmf : Zd Zg Zew := capStep Zx (Zl 284 138 0 (Zb Zh 39 (unW 0x32f9bfb4fa2f9bfdd9bfb2fb2f62fb2f1462f5b2f62ffb13bf162f2b62f2b3e62f9bf62f9bf60adf9bfbc50001ff62f18f62f9bf1e0001ff 7))) (by decide +kernel)
def Zex : List Zj := Zm Ze 256 7 [0x45008140d1c3d,0x408382410843d,0x420081424843d,0x42008380c843d,0x420380c843d,0x42008980c843d,0x42008340c843d,0x4202c140c843d,0x45008140c843d,0x83424109c3d,0x82c1424109c3d,0x4200814249c3d,0x42008380c9c3d,0x42008980c9c3d,0x42008340c9c3d]
set_option maxHeartbeats 0 in
lemma Zmg : Zd Zg Zex := capStep Zx (Zl 284 138 0 (Zb Zh 38 (unW 0xfbb2f62f8b62f5fbb2fdb5a17dfdb5cbdb1e228f9bf28f9bf8b9bf28fcc28f8bb0f9d8b9bf10f1b11ef8b9bf32f9bf5e0001ff 7))) (by decide +kernel)
def Zey : List Zj := Zm Ze 256 7 [0x4202c140c9c3d,0x45008140c9c3d,0xf408142410183d,0x4c08142410183d,0x408174410183d,0x420380c58183d,0x408385c24183d,0x420083824183d,0x420089824183d,0x420083424183d,0x4202c1424183d,0x204c081424183d,0x450081424183d,0x4fc081424183d,0x420081618183d]
set_option maxHeartbeats 0 in
lemma Zmh : Zd Zg Zey := capStep Zx (Zl 284 138 0 (Zb Zh 27 (unW 0xb2f81f89f24fa17dfa17df20f52bb2f52bb2f62fc6f62fad0a0001ff9dc80df8ba5bdfa5bdf89fa17df7e0001ffb2f 6))) (by decide +kernel)
def Zez : List Zj := Zm Ze 256 7 [0x420081554183d,0x40838cc0c183d,0x408385c0c183d,0x4202c480c183d,0x45008480c183d,0x4202c380c183d,0x45008380c183d,0x4202c980c183d,0x4202c340c183d,0x45008340c183d,0x4214c140c183d,0x40a040c103d,0x409b00c103d,0x83424101901,0x82c1424101901]
set_option maxHeartbeats 0 in
lemma Zmi : Zd Zg Zez := capStep Zx (Zl 284 138 0 (Zb Zh 41 (unW 0xdb51bdb4ccb3b11ef1b0e217cdf6bed28c50e6b2b11ef2d6dad0b41f9d0b8b8bad2b11efb2fb2f62f8b62f8b060001ff62f0a1dfadb2f 7))) (by decide +kernel)
def ZeA : List Zj := Zm Ze 256 7 [0x4200814241901,0x42008380c1901,0x42008980c1901,0x42008340c1901,0x4202c140c1901,0x45008140c1901,0x42008140c193d,0x408140c193d,0x4083824101911,0x4200814241911,0x42008380c1911,0x420380c1911,0x42008980c1911,0x42008340c1911,0x4202c140c1911]
set_option maxHeartbeats 0 in
lemma Zmj : Zd Zg ZeA := capStep Zx (Zl 284 138 0 (Zb Zh 55 (unW 0x28fa1ddf528ffa5df58bfa5df20f28f8d28f6b11ef7a11ef172df558b7b11effa5df34f21ffa5dfc2f4cfe5df59b9b5c60df10fc9bdf6b11effa5df5b11ef13f2df172df144b11ef9b4cfa5dfb2f5b2ffbb2f62f62f5be0001ffb2f 12))) (by decide +kernel)
def ZeB : List Zj := Zm Ze 256 7 [0x45008140c1911,0x408480c1019b5,0x4202c140c19b5,0x45008140c19b5,0x408a00c1018bd,0x46008140c115d,0x460081470115d,0x408a00c101881,0x4081ca0881081,0x474081ca01081,0x420601c140d75,0x420601c147175,0x420480c191e,0x408a00c101885,0x42038241886]
set_option maxHeartbeats 0 in
lemma Zmk : Zd Zg ZeB := capStep Zx (Zl 284 138 0 (Zb Zh 27 (unW 0xe8f10f84f8cffe5dfd0f5bfed5fb08e1df8e1df52cc15cf99fd0f50f9ba1ddfedabff8ffe5df 5))) (by decide +kernel)
def ZeC : List Zj := Zm Ze 256 7 [0x46008b80c1161,0x4600814701161,0x20083424189e,0x202c1424189e,0x420480cd41a,0x408a00c105419,0x8345c24641a,0x20083424641a,0x202c1424641a,0x408a00c581019,0x834a858101a,0x408380ce81019,0x4081488e81019,0x4740814e81019,0x4083984241019]
set_option maxHeartbeats 0 in
lemma Zml : Zd Zg ZeC := capStep Zx (Zl 284 138 0 (Zb Zh 24 (unW 0xfd50fa9bdf41158beda5f558af97fc4f20f8d20fe8f8cf58cfba11efbf0001ff 4))) (by decide +kernel)
def ZeD : List Zj := Zm Ze 256 7 [0x834a824101a,0xf409f424101a,0x4c08e024101a,0xf4083424101a,0x4c083424101a,0x408a0dc0c1019,0x408a0880c1019,0x5b808480c1019,0x46c08a00c1019,0x42008a00c1019,0x47408a00c1019,0x46c60b80c1019,0x42060b80c1019,0x409ec0c101a,0x40ab40c101a]
set_option maxHeartbeats 0 in
lemma Zmm : Zd Zg ZeD := capStep Zx (Zl 284 138 0 (Zb Zh 27 (unW 0xb9f84f99f46f8bf2d99f23d23d2bb1ddf9bd0fb4fd0f6cfe5df0a1df8e1df99f34f21f34f730001ff4d0001ff 6))) (by decide +kernel)
def ZeE : List Zj := Zm Ze 256 7 [0x46c6014701019,0x4206014701019,0x47c0815841019,0x420480d041a,0x42038dc581a,0x42008140ce819,0x4200815842419,0x8345ca8241a,0x204c08e0241a,0x204c0834241a,0x4fc0834241a,0x204c2c14241a,0x4fc2c14241a,0x4206014700c19,0x4203a1c0c1a]
set_option maxHeartbeats 0 in
lemma Zmn : Zd Zg ZeE := capStep Zx (Zl 284 138 0 (Zb Zh 22 (unW 0x60001ffabfb40001fffa0001ff250001ff47fb4f5030001ffd40001ff89f8db4fa9bdf199f4a1dfa5bdf222bb1ddf 6))) (by decide +kernel)
def ZeF : List Zj := Zm Ze 256 7 [0x2008358c0c1a,0x202c158c0c1a,0x40849980c1a,0x42008a00c19,0x54409400c1a,0x421b82c140c19,0x451b808140c19,0x422d808140c19,0x6d808140c19,0x4206008b80c19,0x42060b80c19,0x42009b00c1a,0x4206008147019,0x42060147019,0x408145d8419]
set_option maxHeartbeats 0 in
lemma Zmo : Zd Zg ZeF := capStep Zx (Zl 284 138 0 (Zb Zh 54 (unW 0x2fbd1f32ddf0e2d90df82b2b0c0c2b4ca5f0c4760001ff560001ffa0f99f2b60adf0c60adf0c2b2bc2f60adf6cba11ef7c2b12b0c0c2b8b11ef0e17c10c1b0a1df100001ff1e0cdd0c0caf0001ff 10))) (by decide +kernel)
def ZeG : List Zj := Zm Ze 256 7 [0x4201ca00c1055,0x420601cb80d79,0x420601c147179,0x4081ca00c1139,0x8345cc02466,0x408380dd811,0x408340dd811,0x42060140d7c11,0x4206014717c11,0x4201ca00c5811,0x4081ca0885811,0x474081ca05811,0x4201c380ce811,0x8c081c14e811,0x834a8c02412]
set_option maxHeartbeats 0 in
lemma Zmp : Zd Zg ZeG := capStep Zx (Zl 284 138 0 (Zb Zh 44 (unW 0x750001ffa5bdf00a5bdf440b9bdf50f48b58b0fd25110f20ee0df008c4601ef1e6b00a0ea7df4601ef1e8b9b11ef9d0df560adf9d0df50fef0001ff 8))) (by decide +kernel)
def ZeH : List Zj := Zm Ze 256 7 [0x4c0840e02412,0x4c0840342412,0x4084a400c12,0x408a0ec0c11,0x4081ca1200c11,0x4081ca0cc0c11,0x4200840a00c11,0x40840a00c11,0x4d8081ca00c11,0x8c081ca00c11,0x4206150b80c11,0x4600840b80c11,0x4206040b80c11,0x4601c16dc7011,0x4206150147011]
set_option maxHeartbeats 0 in
lemma Zmq : Zd Zg ZeH := capStep Zx (Zl 284 138 0 (Zb Zh 31 (unW 0x2ad0df5cb240f2b240fba11ef262fad0df20f1e0c2f02e7df40f40f4b7c6c8daf0001ffaa4b5fd 5))) (by decide +kernel)
def ZeI : List Zj := Zm Ze 256 7 [0x4600840147011,0x4206040147011,0x650601c147011]
set_option maxHeartbeats 0 in
lemma Zmr : Zd Zg ZeI := capStep Zx (Zl 284 138 0 (Zb Zh 5 (unW 0x6d9bdf22b2 1))) (by decide +kernel)
set_option maxRecDepth 16384 in
def Zwg : List Zj := (((((ZhW ++ ZhX) ++ (ZhY ++ ZhZ)) ++ ((Zia ++ Zib) ++ (Zic ++ (Zid ++ Zie)))) ++ (((Zif ++ Zef) ++ (Zeg ++ (Zeh ++ Zei))) ++ ((Zej ++ Zek) ++ (Zel ++ (Zem ++ Zen))))) ++ ((((Zeo ++ Zep) ++ (Zer ++ (Zes ++ Zet))) ++ ((Zeu ++ Zev) ++ (Zew ++ (Zex ++ Zey)))) ++ (((Zez ++ ZeA) ++ (ZeB ++ (ZeC ++ ZeD))) ++ ((ZeE ++ ZeF) ++ (ZeG ++ (ZeH ++ ZeI))))))
set_option maxRecDepth 16384 in
lemma Zp : Zd Zg Zwg := (Za (Za (Za (Za (Za ZoM ZoN) (Za ZoO ZoP)) (Za (Za ZoQ ZoR) (Za ZoS (Za ZoT ZoU)))) (Za (Za (Za ZoV ZlP) (Za ZlQ (Za ZlR ZlS))) (Za (Za ZlT ZlU) (Za ZlV (Za ZlW ZlX))))) (Za (Za (Za (Za ZlY ZlZ) (Za Zma (Za Zmb Zmc))) (Za (Za Zmd Zme) (Za Zmf (Za Zmg Zmh)))) (Za (Za (Za Zmi Zmj) (Za Zmk (Za Zml Zmm))) (Za (Za Zmn Zmo) (Za Zmp (Za Zmq Zmr))))))
def Zig : List Zj := Zm Ze 256 8 [0x408140c10bd69,0x408140c108569,0x46c08140c101969,0x42008140c101969,0x42008140c1969,0x42008140c1ae1,0x42008140c19dd,0x46c08140c101b49,0x42008140c1a55,0x40840140c1255,0x408380c1018bc29,0x42008140c18bc29,0xc408140c10bc29,0x408140c115c29,0x4081470115c29]
set_option maxHeartbeats 0 in
lemma ZoW : Zd Zg Zig := capStep Zp (Zl 284 573 0 (Zb Zh 151 (unW 0x25cf24021df0e23f2df1e25cf24f11df1e12f2df221125cf2432f11a7fb50df112212aaf38f2bb0f15cf38fd0fa31df1f2df8b2f631ef240f29212210e2bb7f9b7f0c2b91e2b13d2bf5f0e2bb7f9b7f0c2b92e12b2b0c0c2b0e17c2e1b631ef2b6aedf2b0c0c56f2b9af2be631ef5d50dffb112e2bb631ef3db631ef9af2e631ef3d2b2bfdfecedf6acdf28cf42cdf2d631ef51b50df0e10e26acdf25cf56f24b631ef32f156f11a7fb50df0e10e2 22))) (by decide +kernel)
def Zih : List Zj := Zm Ze 256 8 [0x408140c134c29,0x408380c10188029,0x42008140c188029,0x4081c3888108029,0x474081c38108029,0x474081c34108029,0x8c081c14108029,0x420081c140d7429,0x420081c14717429,0x408380c10188429,0x42008140c188429,0xc408140c108429,0x46008140c116029,0x408140c116029,0x408140c135029]
set_option maxHeartbeats 0 in
lemma ZoX : Zd Zg Zih := capStep Zp (Zl 284 573 0 (Zb Zh 87 (unW 0xe0163f00f004001128cf2fb1163f00f8cf2442118cf421df63ffbdf2df28cf25b50df112212fb52b1121df8cff5fd0faf2df8bb7f0021df8f2dfb7f4f11df50e041e04040e0548f560f48f48f4f2df0e041e10e011 11))) (by decide +kernel)
def Zii : List Zj := Zm Ze 256 8 [0x42008140c189c29,0x42008140ee41829,0x408380c10541829,0x42008140c541829,0x42008140c641829,0x408380c58101829,0x408148858101829,0x474081458101829,0x8340c24101829,0x82c140c24101829,0x408145c24101829,0x408148824101829,0x83424101829,0x82c1424101829,0x46c081424101829]
set_option maxHeartbeats 0 in
lemma ZoY : Zd Zg Zii := capStep Zp (Zl 284 573 0 (Zb Zh 103 (unW 0x4cccb4f4d2bf5f2db4ddb4d10fbbf503f5bf9b44f10f8d20e3b0e4d46f42f4d42f84fc60001ff24d235fed2524d4d2cb23b23b3b23b223b2524baf823d4d10f4d4f4af4d2af42f4d42f10f6d03f160001ff219f42f2c4dcb2cb3b23b3b621df09f5803df4d4f641dfed703df232f521df103df0e2b1 15))) (by decide +kernel)
def Zij : List Zj := Zm Ze 256 8 [0x420081424101829,0x47c081424101829,0x474081424101829,0x40838dc0c101829,0x40815200c101829,0x40814a80c101829,0x40838880c101829,0x40834880c101829,0x46c08380c101829,0x42008380c101829,0x47408380c101829,0x46c09880c101829,0x46c08340c101829,0x42008340c101829,0x47408340c101829]
set_option maxHeartbeats 0 in
lemma ZoZ : Zd Zg Zij := capStep Zp (Zl 284 573 0 (Zb Zh 61 (unW 0xf0f4b9b2c4b52c22b24b2af5df5f26cf5f3d531df513df521dfd0f50c6cf5fd0f313dfd1f821df2c48f28c48f113dfd0f3d431df884838f013dfd0fddc4f4dcccc5af4d64f57fcccce2f4d22b 10))) (by decide +kernel)
def Zik : List Zj := Zm Ze 256 8 [0x46c2c140c101829,0x4202c140c101829,0x5cc08140c101829,0x4d808140c101829,0x4f408140c101829,0x4e408140c101829,0x5d008140c101829,0xc46c08140c101829,0x75408140c101829,0x44c08140c101829,0x4b408140c101829,0xc42008140c101829,0x8c08140c101829,0x48c08140c101829,0x47c08140c101829]
set_option maxHeartbeats 0 in
lemma Zpa : Zd Zg Zik := capStep Zp (Zl 284 573 0 (Zb Zh 63 (unW 0x4554b864f9cc4b50f8959be1fc50001ff4535f0e4cd0e43d214b9c14b5992b4b3d2becedf24b9c14b5914b9b94b9c4b9c252b22b2f2fab2 7))) (by decide +kernel)
def Zil : List Zj := Zm Ze 256 8 [0x46c60140c101829,0x42060140c101829,0x46c08b80c101829,0x42008b80c101829,0x46c081470101829,0x420081470101829,0x42008140c581829,0x42008140d241829,0x42008140c241829,0x408145c241829,0x4200814241829,0x4200814700c1829,0x4200814dc0c1829,0x40814cc0c1829,0x408145c0c1829]
set_option maxHeartbeats 0 in
lemma Zpb : Zd Zg Zil := capStep Zp (Zl 284 573 0 (Zb Zh 86 (unW 0x550e3d9883d83d83d93d4cb77f9c8cbcb9cb438f2bf11df723df552b9b20f2b0e0c8d3e2b5c4f0e3dfd83d3d81e3d55948fb31df09fcc3d252b3d2bf5f24c3d252b3db0ff5f2fb1210f2d2b12becedf210fa13df 11))) (by decide +kernel)
def Zim : List Zj := Zm Ze 256 8 [0x42008380c1829,0x42008980c1829,0x42008340c1829,0x450082c140c1829,0x420082c140c1829,0x4202c140c1829,0x4206008140c1829,0x4204c08140c1829,0x45008140c1829,0x4742008140c1829,0xc42008140c1829,0x42060140c1829,0x42008b80c1829,0x4200814701829,0x75808140c125829]
set_option maxHeartbeats 0 in
lemma Zpc : Zd Zg Zim := capStep Zp (Zl 284 573 0 (Zb Zh 132 (unW 0x167df22b2b0c0c2b2b021df2b59b1e2b5db7f0cb7f0c0e2b5233df0e2bab2b2b0c0c2b2b421df2b50f0c2b33f723df1e2b0c0c2bccd50df550001ff12e2b12d6c09f9c2b90c2b2b90e2b9ab6c19f2b6c0c321df63f50f533df2b0731ef2b0c0c8d2b20f4e2b0c6c52bab0c52c2b2b6c6ccc2b52b6c2b2bb0f2b2bb7f0c6c6c0cb14df6c0cb7f9b7f2e0c6c0cd8f6c0c121df0c0cc23df6c0e0c 20))) (by decide +kernel)
def Zin : List Zj := Zm Ze 256 8 [0x81c340c24105429,0x81c3424105429,0x82c1c1424105429,0x4201c380c105429,0x4081c145c245429,0x4081c145c0c5429,0x450081c140c5429,0x420081c140d7829,0x420601c140d7829,0x4081c380c113829,0x408140dd81029,0x42008140d7c1029,0x4200814717c1029,0x4201c380c581029,0x4081c3888581029]
set_option maxHeartbeats 0 in
lemma Zpd : Zd Zg Zin := capStep Zp (Zl 284 573 0 (Zb Zh 70 (unW 0x243dfab31df50f443df002021df2043df041f11df2cc0e047121ef0e10200f0e040e01e1b33df9d0df421dffba33dfb7f9d0df750001ff7c45724f7521df833df8b0ecaf51f234f22caf0dd0220651fe8fa01c0001ff 11))) (by decide +kernel)
def Zio : List Zj := Zm Ze 256 8 [0x4081c3488581029,0x474081c38581029,0x474081c34581029,0x8c081c14581029,0x20081c340c241029,0x202c1c140c241029,0x408145cc0241029,0x40814c0241029,0x40814ec241029,0x4081c1590241029,0x4081c1520241029,0x4081c156c241029,0x81c345c241029,0x82c1c145c241029,0x81c3488241029]
set_option maxHeartbeats 0 in
lemma Zpe : Zd Zg Zio := capStep Zp (Zl 284 573 0 (Zb Zh 111 (unW 0xea9baa5f2aa0ad40001ffa8c06a68c73fd1f71fb9f0673f73f2d4c4cf529b73f05c5c73fe1f35fcb450001ff73f5c05c04f0604f604f004f0e5a52aa1731ef81e255225f25f281e271f8820d56cb0a02c84f664f169df0d58df1e0e4ddf621df064f409b004064fa0343dfa0a 14))) (by decide +kernel)
def Zip : List Zj := Zm Ze 256 8 [0x20081c34241029,0x7c081c34241029,0x74081c34241029,0x420084014241029,0x4084014241029,0x50082c1c14241029,0x20082c1c14241029,0x7c082c1c14241029,0x202c1c14241029,0x7c2c1c14241029,0x4c081c14241029,0x204c081c14241029,0x8c081c14241029,0x7c8c081c14241029,0x4fc081c14241029]
set_option maxHeartbeats 0 in
lemma Zpf : Zd Zg Zip := capStep Zp (Zl 284 573 0 (Zb Zh 152 (unW 0x2d2f2f044f60080f64f0f631ef1c3e07bf040041b84f006f44f1b0f631ef1c1e0750001ff1b01b2e0c8f29f0001f0001feddcdce4ff6f1b29f61b60e1b0080f084f0dc06f46f61b84f0dcb9f6ccf631efb4f254f40f81e25cc45f40f2b2a2a1ca051f1ea229f068c8c4cf251f80f1c80f051f80f80f64f5c2731ef5c80fba0001ff251f750001ff5c0600e01f4cffbfb206f1c06f006f1b84f084f1be2f06f061b60e1b 21))) (by decide +kernel)
def ZeJ : List Zj := Zm Ze 256 8 [0x40815640c1029,0x40814c00c1029,0x40838ec0c1029,0x40834ec0c1029,0x4081c15900c1029,0x4081c39200c1029,0x4081c35200c1029,0x4081c38cc0c1029,0x4081c34cc0c1029,0x4081c156c0c1029,0x81c34a80c1029,0x81c345c0c1029,0x82c1c145c0c1029,0x4200840380c1029,0x40840380c1029]
set_option maxHeartbeats 0 in
lemma Zms : Zd Zg ZeJ := capStep Zp (Zl 284 573 0 (Zb Zh 109 (unW 0xf631ef0e40f4b8b50e40f8b6c40fd43df73f0d010f073f73f0e2c5c5c73f5c5c02d08fcb2c2c5c05c8c2c04f02c00ba0001fffc0e05c00750001ff05c08c08c57625ccb684f641dfc43df60f6251dfb43df2aa051df242f2c4b26b26b0ea4ba43dfaa8ba8b225f183c21212daf3731ef83c2121 15))) (by decide +kernel)
def ZeK : List Zj := Zm Ze 256 8 [0x4d8081c380c1029,0x8c081c380c1029,0x4d8081ee80c1029,0x40840980c1029,0x8c081d400c1029,0x4200840340c1029,0x40840340c1029,0x4d8081c340c1029,0x8c081c340c1029,0x7c081c340c1029,0x4200950140c1029,0x4206150140c1029,0x4082cb0140c1029,0x408b0140c1029,0x4082c40140c1029]
set_option maxHeartbeats 0 in
lemma Zmt : Zd Zg ZeK := capStep Zp (Zl 284 573 0 (Zb Zh 119 (unW 0x240f51240f23c1221240f3b0001ff1ad0df421df210f553df10ad0df46f27c451f80f80f51f80f80f5c5c064f5c2731ef5c80f2c51f55c00e01f5cfc051f005c2e02c8bf08c008c67b5c2240f40ffb2cb2c4b6b226b2c40fc2f5d280f51f001c2e0a5f5008c008cf631ef1e40f4b8b40f40f92e0531df041f50e080ff43df 16))) (by decide +kernel)
def ZeL : List Zj := Zm Ze 256 8 [0x4202c40140c1029,0x4600840140c1029,0x44c0840140c1029,0x4206040140c1029,0x40b5c140c1029,0x7c082c1c140c1029,0x7c2c1c140c1029,0x650081c140c1029,0x8c20081c140c1029,0x7c8c081c140c1029,0x1448c081c140c1029,0x570081c140c1029,0x4200840b80c1029,0x40840b80c1029,0x4081c14cc701029]
set_option maxHeartbeats 0 in
lemma Zmu : Zd Zg ZeL := capStep Zp (Zl 284 573 0 (Zb Zh 75 (unW 0x2cb64731ef5d40f24bfb0e240fb0f2353df0057b74003f05040080f064f400e4ddf71f01f17b63e00d931df001f0001f080f2e03c100112b210f753df40fa51df140f63f10f653df29cfab2 10))) (by decide +kernel)
def ZeM : List Zj := Zm Ze 256 8 [0x4081c16dc701029,0x420084014701029,0x4084014701029,0x4d8081c14701029,0x650081c14701029,0x4081c141080d1,0x48c08140c1018d1,0x408140c1018d1,0x4081c145810d1,0x47c081c142410d1,0x4081c142410d1,0x4081c380c10d1,0x4081d400c10d1,0x4081c340c10d1,0x420081c140c10d1]
set_option maxHeartbeats 0 in
lemma Zmv : Zd Zg ZeM := capStep Zp (Zl 284 573 0 (Zb Zh 104 (unW 0x400e4ddf52cbf51f3e0506b006bcbf51f3e05008c008c2e0508b008b2e0502002064f64f169df0d58df1e0e4ddf10f064f0b531efb531ef09b5520f49b44cd411419b20f661df40044e02069b00f631ef240f0e2fb0e240f2b24c2cb453df6 12))) (by decide +kernel)
def ZeN : List Zj := Zm Ze 256 8 [0x47c081c140c10d1,0x544081c140c10d1,0x44c08140c101869,0x408140c101869,0x4204c08140c1869,0x42008140c1869,0x4081c140c105469,0x4c081c14241069,0x204c081c14241069,0x420081c14241069,0x4081c14241069,0x420081c380c1069,0x4081c380c1069,0x420081ce00c1069,0x4081ce00c1069]
set_option maxHeartbeats 0 in
lemma Zmw : Zd Zg ZeN := capStep Zp (Zl 284 573 0 (Zb Zh 103 (unW 0xdc00e1f0e02c46f008d0df060f2cddddfd60f0e046f8b7c0060fe2fc2f60f7c0f631eff2f0e046f206059bf0f07cf69b4c0a0fc2f1b0f631ef71f1e02af8c0df01b959b9520ffb92bfb4c1b3f9b4c4c2b9b510f99fb4c12b14c9bb3f92b0400ac0001ff010064f 13))) (by decide +kernel)
def ZeO : List Zj := Zm Ze 256 8 [0x4081c980c1069,0x420081c340c1069,0x4081c340c1069,0x44c0840140c1069,0x40840140c1069,0x4202c1c140c1069,0xf04c081c140c1069,0x4b4081c140c1069,0x422b81c140c1069,0x420081dbc0c1069,0x4081dbc0c1069,0x4082c140c1018f9,0x4e408140c1018f9,0x408140c1018f9,0x4f408140c101909]
set_option maxHeartbeats 0 in
lemma Zmx : Zd Zg ZeO := capStep Zp (Zl 284 573 0 (Zb Zh 86 (unW 0x4c34fe1f1bfdcdf9b9bc4ffd59b260dfc2f150f72f2d9b72f20f21f72f4c103f00dc046f000f7cd1f2cdc5dc7c0d1b34f7c0977dfdc0977dfa0fc7f6f631ef9b9bb4f914c1cc9b1b00e2f002c46f006b06b2c8d0fd7af61e098b09 12))) (by decide +kernel)
def ZeP : List Zj := Zm Ze 256 8 [0x46c08140c101909,0x408140c101909,0x4d8081c140c123d,0x4081c140c123d,0x408140c10183159,0x4082c140c101959,0x4081c140c119445,0x82c1c140c10ac45,0x4081c140c10ac45,0x408140c10183045,0x4082c140c183045,0x408140c183045,0x4081c1424103045,0x4081c480c103045,0x4081c380c103045]
set_option maxHeartbeats 0 in
lemma Zmy : Zd Zg ZeP := capStep Zp (Zl 284 573 0 (Zb Zh 107 (unW 0xaa1df7c0f3fc52dfa4c6a1df7c070fb52dfa8a1df15f01b201df99f259b10fdd37f227c7cd1f11f4e8fdd1ababfbedddab2deaf2e4fab72fc2f7ca10001ffab23f5f0001ff9b7bff8f7c24f4a0dfa69b51fdbdf211dfa2d0424df7cab531efafbfb4c110f00f1600001ffab23fb12df0e0cc10104c520f66ffb4c111b19f0001ff66ff5f21 17))) (by decide +kernel)
def ZeQ : List Zj := Zm Ze 256 8 [0x4081c340c103045,0x4201c140c103045,0x4081e080c103045,0x4081ca40c103045,0x4081c1548103045,0x4082c140c101845,0x4082c140c1845,0x408140c1845,0x4081c140dc41045,0x4081c140d041045,0x4082c1c14241045,0x4081c14241045,0x4082c1c480c1045,0x4081c480c1045,0x4082c1c380c1045]
set_option maxHeartbeats 0 in
lemma Zmz : Zd Zg ZeQ := capStep Zp (Zl 284 573 0 (Zb Zh 110 (unW 0xf8f0d4fcbff8f82f82f0d1fbc8df8fbaf82f0fbf8f50ff2f05282f51f02252215f01e282f0052d1110f0dc2f2faf29b7c7ccc7c220f2e404fe15731efcbffdcdf9b57c59b11f54c2fed51edfbedf2f2afed57f10b1df7ca072df511df9b82f5f0cdf0acfa57c611dfc9f511dfda1df7c0dc9f072dfcc7a1df7c01b562dfa 16))) (by decide +kernel)
def ZeR : List Zj := Zm Ze 256 8 [0x4081c380c1045,0x4082c1c340c1045,0x4081c340c1045,0x4202c1c140c1045,0x450081c140c1045,0x4082c1e080c1045,0x4082c1ca40c1045,0x4082c1c15481045,0x4081c140dc445,0x42c1c140c103095,0x4081c140c103095,0x4201c140c103095,0x41c140c103095,0x4082c1c140c1095,0x4202c1c140c1095]
set_option maxHeartbeats 0 in
lemma ZmA : Zd Zg ZeR := capStep Zp (Zl 284 573 0 (Zb Zh 104 (unW 0x282f2d582f82f9b22fb0e20e51f9b51f6731ef6226282fc7fdd1dfc9f172df82fc7fe2fab023fa82f57cfa5fab01ddf1e026731ef110008f000d611dfa5cc150fcc82ff8f05f8f151182f10f8d19bcbf51ff8f82f206b6b56b6b82f01e6bf8f05f8f82f82f08b8bdb1df8b8b82f01e8b 14))) (by decide +kernel)
def ZeS : List Zj := Zm Ze 256 8 [0x42c1c140c1095,0x420081c140c1095,0x4081c140c1095,0x4201c140c1095,0x408140c10183195,0x4201c140c103195,0x4081c140c120d,0x82c140c101830ad,0x408140c101830ad,0x81c480c1030ad,0x81c340c1030ad,0x202c1c140c1030ad,0x4201c140c1030ad,0x82c1ca40c10ad,0x4092c140c101929]
set_option maxHeartbeats 0 in
lemma ZmB : Zd Zg ZeS := capStep Zp (Zl 284 573 0 (Zb Zh 141 (unW 0xdbfb9b4599df63f63f00550e09bfb24d0df6abc9f0d9b36f260001ff9babfdbdf0e0cceb0001ff95fdf8731ef9531efbd00f30001ffcbf00901df1e0cceb0001ff095fdf8731ef9531ef111df00140001ffcbf00901df00ed2c0001ff63f4a0df5a1df223f1e0001ffed10f63f6c0001ff140001ffabfdbdf0ea5750dfa0d548f7731ef4c1aa132f0dcdf424dfc9fbb0001ffb531efb40001ff23f424df251f251f251f0d251f51e21251f251f82f251f250f0e21221282fcc551ffdcdf251f82f251f25d1df2e2 25))) (by decide +kernel)
def ZeT : List Zj := Zm Ze 256 8 [0x408140c101929,0x4212c1c140c1129,0x610081c140c1129,0x420081c140c1129,0x4201c140c1129,0x4094c140c101931,0x408140c101931,0x408140c1018bc31,0x408140c10188031,0x4201c140c108031,0x4081c1488108031,0x474081c14108031,0x4081c140c11c831,0x4081c140dc831,0x4081c1411ac31]
set_option maxHeartbeats 0 in
lemma ZmC : Zd Zg ZeT := capStep Zp (Zl 284 573 0 (Zb Zh 113 (unW 0xe00dbc0001ff0090f050bf2e0adbf9fbdf2d20fa0010b531efb531ef0154caabe4fab531ef119fbdf42e9df48f5af132f2e9df1b9f48f67f15af38f56f67f23f112fdcdf3bdb3b5cc5ed6a4df20d0001fff20001ffdbfb2d6169df41bd58df12f0631ef5442f531efac0df140dc5244051dc50f223bd58dfdb0631ef5ee1df44f531efcd1141 17))) (by decide +kernel)
def ZeU : List Zj := Zm Ze 256 8 [0x408140c10191c31,0x408140c10188431,0x408140c10189c31,0x408140c11c01831,0x408140c10d41831,0x408140c10541831,0x408140c10641831,0x408140dc4101831,0x408140d04101831,0x408140c58101831,0x408140c24101831,0x4082c1424101831,0x4081424101831,0x40816140c101831,0x40814dc0c101831]
set_option maxHeartbeats 0 in
lemma ZmD : Zd Zg ZeU := capStep Zp (Zl 284 573 0 (Zb Zh 69 (unW 0x538f90f1cb4bf4cebfb531ef423bdb8bf539f5af67f50f20d0001fff2f2600001ff2dbfbbe0001ff320001ffd4f37fd1f4d4fd1f4d4f1f0001ff930001ff28c0001ff0d130001ffebf71f15151fd26c0001ffab57f020001ffbaf9af57f115f5fcbf11ff1df11 13))) (by decide +kernel)
def ZeV : List Zj := Zm Ze 256 8 [0x40814880c101831,0x4082c480c101831,0x408480c101831,0x4082c380c101831,0x408380c101831,0x4082c340c101831,0x408340c101831,0x46c2c140c101831,0x4202c140c101831,0x4e408140c101831,0x46c08140c101831,0x45008140c101831,0x42008140c101831,0x53408140c101831,0x47408140c101831]
set_option maxHeartbeats 0 in
lemma ZmE : Zd Zg ZeV := capStep Zp (Zl 284 573 0 (Zb Zh 103 (unW 0xc0f54c0f1b0001ff4c0f21f1c0001ff21abc0f0d1730001ffc0f150001ffababf5f21abc0f72f9f0001ff1730001fffd0d2c0001ff2730001ffd9fabcf0001ff2600001ff2cbfc0fc0f3b545f54bfc0f24f223f03f6bba1df6bc0ffbaf0001ffc00001ffd0fc0fdbc0f549f5c0ffc0001ffd0f23f57f8baa1df8bc0ffb4f0001ffe00001ffd0fcbfdbc0f5b5f5c0f24fc0f45fd0f23f8dd1ff0fe91dffb2f0001ff850001ff0d48f2e1df1 22))) (by decide +kernel)
def ZeW : List Zj := Zm Ze 256 8 [0x46c140c101831,0x420140c101831,0x4082ca40c101831,0x408a40c101831,0x450082c140c1831,0x420082c140c1831,0x4202c140c1831,0x45008140c1831,0x42008140c1831,0x420140c1831,0x408140c136031,0x4201c140c10d431,0x4081c1424105431,0x4201c140c105431,0x41c140c12ec31]
set_option maxHeartbeats 0 in
lemma ZmF : Zd Zg ZeW := capStep Zp (Zl 284 573 0 (Zb Zh 168 (unW 0x2060e0512640001ff11e00dab0011012b4c2bcc0c0df2f0c2b2d50d97fa2f0c2ba50001ffa2f0c0b0001ff71f33fdd5d00001ff39fa2f0c8c0001ffc50001ff5e0001ffd91df2babcc4ca2f5e1f0c560001ff19f97fab45f5ddd00001ff2ba0f12bab0dab2d4ce1f760001ff9f0001ff1200001fffaf2b142df0a1dffdcdf4c8da2f4c21f0caaf19f260001ffcb0001ff36ff2f58de00001ff042dff91df9bad0001ff720001ffabf6ffafdbfb33f23fdbdb23f640001ff5a5f523fae0001ff4a0dfdb7c7c910001ff00f29fdbc0ffb7af18f0bf221f0d9b2ba0f0d0c0d160001ff22de0001ff0d11e10001ff25fd5bf0eab22de0001ff11ca1df1 32))) (by decide +kernel)
def ZeX : List Zj := Zm Ze 256 8 [0x4081c140c113831,0x4201c140c106431,0x4081c140ec01031,0x408140ec41031,0x4201c140d041031,0x4201c140c581031,0x4081c1488581031,0x41c140de01031,0x4201c140d241031,0x4201c140c241031,0x4081c145c241031,0x4202c1c14241031,0x450081c14241031,0x420081c14241031,0x47c081c14241031]
set_option maxHeartbeats 0 in
lemma ZmG : Zd Zg ZeX := capStep Zp (Zl 284 573 0 (Zb Zh 65 (unW 0x1e024f0dc8af201b24f052dc550001ff22d77f2c0001ff0f30001ff0d5cb0001ff00dbf9fbdf0acba0d63f0e0540001ff5750001ff1e0a9fbdf7121efdbffbfa0bf0e0b531efb531ef01168f0001ff00d6740001ff502df101 12))) (by decide +kernel)
def ZeY : List Zj := Zm Ze 256 8 [0x4201c14241031,0x47c1c14241031,0x4081ca4241031,0x4201c16140c1031,0x40814ec0c1031,0x4081c15980c1031,0x4081c14cc0c1031,0x4081c145c0c1031,0x4202c1c480c1031,0x450081c480c1031,0x420081c480c1031,0x4201c480c1031,0x4202c1c380c1031,0x450081c380c1031,0x420081c380c1031]
set_option maxHeartbeats 0 in
lemma ZmH : Zd Zg ZeY := capStep Zp (Zl 284 573 0 (Zb Zh 101 (unW 0x24f8af82ff3f24f058b70fa50001ff82f60f77f70fdc92f1bf70f1bf92f33f44f82f70facf7c1df77fa50001ff82f70f77f5f8f7bf82f0da5f0ac0001ff0f00001ffaba5f7bf2aba5f160001ff120ea0dab2a1150a0001ff45ff20001ff51f0dcdf0fb001c1c006c0001ffc30001ff0015f15f2e05c0001ffc30001ff0051f0051f65ed1bdca5f97f1b830001ff22f42df2 19))) (by decide +kernel)
def ZeZ : List Zj := Zm Ze 256 8 [0x4201c380c1031,0x450081d9c0c1031,0x4202c1c980c1031,0x420081c980c1031,0x4201c980c1031,0x4202c1c340c1031,0x450081c340c1031,0x420081c340c1031,0x4201c340c1031,0x4082cb0140c1031,0x45008b0140c1031,0x408b0140c1031,0x4082c40140c1031,0x4202c40140c1031,0x4200840140c1031]
set_option maxHeartbeats 0 in
lemma ZmI : Zd Zg ZeZ := capStep Zp (Zl 284 573 0 (Zb Zh 90 (unW 0x9b4cab25ab2bbf24cf0fe1f6af0dab2157f10d8d72f1bbf645f92f92f1b1b4bf1b77f92f700001ff22acf6b45f070f850001ff21b45f056b70f5260f169df0d92fdc92fc50001ff770df0d0d82facf8b18ff3f582f70f8af82f0d24f8af82f60f169df24f70fdc92f18ff3f3b0001ffad1df82f8bacf8b 15))) (by decide +kernel)
def Zfa : List Zj := Zm Ze 256 8 [0x40840140c1031,0x42040140c1031,0x4d8081c140c1031,0x4b4081c140c1031,0x47c081c140c1031,0x4d81c140c1031,0x4204c1c140c1031,0x4b41c140c1031,0x534201c140c1031,0x474201c140c1031,0x47c1c140c1031,0x82c1c900c1031,0x81c900c1031,0x4081c900c1031,0x4202c1ca40c1031]
set_option maxHeartbeats 0 in
lemma ZmJ : Zd Zg Zfa := capStep Zp (Zl 284 573 0 (Zb Zh 134 (unW 0xa0f39f70f5d0001ff71fd00001ffac0ac06cf2e08bf00ac0bcfe20001ff0000f07c6cfbcacac0901df6cf0a0a0e052d0001ffbc6cf130001ff901df662df0a09531efbc000f901df2e07c1b1df6cf4e0fb2d0001ff0fbf0901df430001ff4e00d29f0051f0051f092f551f92f4bf51f1e0ab840001ff63f001977df92f33fba0001ff21e0abf20001ff005ddf013e063f002e4fd58df0d6af0eab51f22d1f12abf0fd58dfe1f6afabab21d62df1 22))) (by decide +kernel)
def Zfb : List Zj := Zm Ze 256 8 [0x450081ca40c1031,0x420081ca40c1031,0x4201ca40c1031,0x4081c15481031,0x4082cb0140c12c9,0x4081c140c10cb65,0x40814a80c1018c9,0x408140c1018c9,0x4081c145c2410c9,0x4081c142410c9,0x81c34a80c10c9,0x4081c380c10c9,0x4081c340c10c9,0x570081c140c10c9,0x4081c140c1369]
set_option maxHeartbeats 0 in
lemma ZmK : Zd Zg Zfb := capStep Zp (Zl 284 573 0 (Zb Zh 120 (unW 0x59adf000631ef4110050004f00cc0e02c506b6b0e0b4f8b060f0051e08d00b4f02c08c08c059adfdd1e0b4f3631ef260e50659bfb4a731ef9419731ef152d9463f419b12aa0a4d0001ffe20001ffaa21aa11cccfbf0fc9f571fc9fd1f45facf9cf4d0dff0cdff0f2d1df7cccf0f4afdc6e0001ffcd1dfacfcce1fd8fdc142df7c 17))) (by decide +kernel)
def Zfc : List Zj := Zm Ze 256 8 [0x4081c140c136d,0x4081c140c12d1,0x40814241019a1,0x408140c1019a1,0x408140c101a45,0x408140c101a49,0x408140c101a01,0x40838ec0c1221,0x40834ec0c1221,0x4082c14ec0c1221,0x408145cc024124d,0x40814c024124d,0x4081c14241079d5,0x4081c380c1079d5,0x4081c340c1079d5]
set_option maxHeartbeats 0 in
lemma ZmL : Zd Zg Zfc := capStep Zp (Zl 284 573 0 (Zb Zh 111 (unW 0x32fb3f63f68c63fa07cf63f3631ef33f29b2215f8821e82d7f0831ef1d7f0831ef6bd7fe731ef1e6bd7f0831ef8bf731efe731ef41fad0e8bcbfbd731ef4c46a4dff531ef4cbfbd731ef4c438df4839df8248cbfb90fc731efcc41141cbed56f8c731ef4c44990df8148cbedc731ef4c890f90f990df82890f80e00d082dfb731ef0110e093631ef11 18))) (by decide +kernel)
def Zfd : List Zj := Zm Ze 256 8 [0x4081c140c1371,0x81c340c107af1,0x4081424101879,0x408380c101879,0x408340c101879,0x4082c140c101879,0x42008140c1879,0x81c3424106479,0x81c340c241079,0x4081c145c241079,0x81c34241079,0x82c1c14241079,0x4b4081c14241079,0x420081c14241079,0x47c081c14241079]
set_option maxHeartbeats 0 in
lemma ZmM : Zd Zg Zfd := capStep Zp (Zl 284 573 0 (Zb Zh 184 (unW 0xfb064f09b28d020fb2f0050f059adf0ac1e0a0f5831efc2fc631ef03631effd0df61631ef1b2acac0ac1b0501b0e021f22c4f21831efac0c631effd0034f0ed0df21e061631ef62d237fc631efcb008c08c0e0cc08c1831ef8c04eddfc631ef2c8c0e061631ef0021831efc631ef9b022e026603831ef55959b14831ef92831ef11977dfdb20fb3f8d92db20f28cb3f3831ef6b52631ef6bdb6b6b2831ef6b0edb3831ef4cdb8b3631ef8bd0f2831efd0f550f2dbdb3831ef5f82df23631ef22831ef2006b1831ef6b41adf6b1631ef20e0b3f6bc631efb2fb2f62fb2f1e141 29))) (by decide +kernel)
def Zfe : List Zj := Zm Ze 256 8 [0x4b4081c380c1079,0x420081c380c1079,0x4b4081e5c0c1079,0x4b4081c340c1079,0x420081c340c1079,0x4202c1c140c1079,0x47c081c140c1079,0x4082c140c101919,0x4081c14241119,0x4081c480c1119,0x4081c380c1119,0x4081c340c1119,0x4202c1c140c1119,0x450081c140c1119,0x408140c10183f75]
set_option maxHeartbeats 0 in
lemma ZmN : Zd Zg Zfe := capStep Zp (Zl 284 573 0 (Zb Zh 83 (unW 0x4911083fcc20f9b83f9b10fcbf51f0e06b6b006b6b6831ef0e08b8bb731ef08b8b6831efcbf0e04c32f8831ef00b01dff8f6831ef0051f227831efb731ef0226831effbfb8dfaf0050064f977df2d5831ef50fb2f66b0cc2711ef50fb2f60ccb3f8b192df62f 13))) (by decide +kernel)
def Zff : List Zj := Zm Ze 256 8 [0x408142410183da5,0x408380c10183da5,0x408340c10183da5,0x42c140c10183da5,0x42008140c183da5,0x42008140c183d0d,0x42008140c190d,0x408380c10183e61,0x42008140c183e61,0x408380c10bc3d,0x408340c10bc3d,0x4082c140c10bc3d,0x42008140cbc3d,0x4082c140c111c3d,0x408142410843d]
set_option maxHeartbeats 0 in
lemma ZmO : Zd Zg Zff := capStep Zp (Zl 284 573 0 (Zb Zh 119 (unW 0x2fb51fcc90f2cd80e25631effbfb4c15fb9d9d81f9d9d56f11b0fb0f119bddf9d4631ef187f450b823f187f28c250001ff6b56f6b6b587f1e6b5631ef87fad0b41f9d0b8b56fadad1b0001ff87fad8bad5631ef11590df8b8b90e595962f55989f534f490df9d2b21f6af41f70df9831ef411b2f977df1ab6b9831efb2f28c5d8b9831ef62f41f6c29831efb2f4c2df76f 19))) (by decide +kernel)
def Zfg : List Zj := Zm Ze 256 8 [0x408380c10843d,0x408340c10843d,0x4082c140c10843d,0x42008140c843d,0x4081424109c3d,0x408380c109c3d,0x408340c109c3d,0x4082c140c109c3d,0x42008140c9c3d,0x408380c5810183d,0x408380c2410183d,0x408145c2410183d,0x408382410183d,0x408342410183d,0x4082c142410183d]
set_option maxHeartbeats 0 in
lemma ZmP : Zd Zg Zfg := capStep Zp (Zl 284 573 0 (Zb Zh 140 (unW 0x4dedf2f7cf23b24d233fcbc7f0e24d23b2e24d4d54d03fdb820001ff4dadd0f4ddcfc3f882d09dfd1fadad8bb57dfd4f71fad8b1e536f1b0f0e1f70df08f11977dfdb20ffbdd112db20f28c6b9b6b6d3e6bdbdb41f9bdb8bdbadd0f8b8bd0f5ed2dbdbec8dfcc90f2cd82e22e528ff2ff4ddf1b0f119bddfccf4631ef1977dfc5ffb9b11c5f22d6bc5f1e6b5631efc5f50fbd7df41f54b2df8bc5f8b6dad0e8b5631ef 21))) (by decide +kernel)
def Zfh : List Zj := Zm Ze 256 8 [0x46c08142410183d,0x42008142410183d,0x47c08142410183d,0x408161810183d,0x408162410183d,0x408155410183d,0x4082c480c10183d,0x4082c380c10183d,0x46c08380c10183d,0x42008380c10183d,0x46c09880c10183d,0x4082c340c10183d,0x46c08340c10183d,0x42008340c10183d,0x46c2c140c10183d]
set_option maxHeartbeats 0 in
lemma ZmQ : Zd Zg Zfh := capStep Zp (Zl 284 573 0 (Zb Zh 76 (unW 0xab114b880df4b5d6b4bfbcc6b6b6c0e8b780df6c8b4bfb4c8b8bfb49fd10001ff6bf2db85822db82822db89822db80e2db56f85822db8224d64f130001ff251f89d0001ff54d680df2c2df4d76f2 10))) (by decide +kernel)
def Zfi : List Zj := Zm Ze 256 8 [0x4202c140c10183d,0x4094c140c10183d,0x40a64140c10183d,0x4f408140c10183d,0x4e408140c10183d,0x44c08140c10183d,0x47c08140c10183d,0x42008140c58183d,0x42008140d24183d,0x42008140c24183d,0x408145c24183d,0x420081424183d,0x40814cc0c183d,0x408145c0c183d,0x42008380c183d]
set_option maxHeartbeats 0 in
lemma ZmR : Zd Zg Zfi := capStep Zp (Zl 284 573 0 (Zb Zh 113 (unW 0xe1f6c9bfd6cfd533f8b6c9d0c780df450001ff780df8b6ccb59884844a90df0e8442cb2d9c844290df8441e5b4ff2f21f33ff80df81f2b680df400001ff680dfad0001ffcbc4f610001ff8a90df90f90fa90df0e83d90f2f0001ff82d09df981f1680df148f189f9b09f1d80df14b864f9151f84b5b3f9114b94bb9f9114b9914b9d2df91980df 17))) (by decide +kernel)
def Zfj : List Zj := Zm Ze 256 8 [0x42008980c183d,0x42008340c183d,0x450082c140c183d,0x420082c140c183d,0x4202c140c183d,0x4204c08140c183d,0x45008140c183d,0xc4042008140c183d,0xf0042008140c183d,0x4081424101901,0x408380c101901,0x408340c101901,0x4082c140c101901,0x42008140c1901,0x4081424101911]
set_option maxHeartbeats 0 in
lemma ZmS : Zd Zg Zfj := capStep Zp (Zl 284 573 0 (Zb Zh 145 (unW 0x2fb51f2d90fd831eff5fc831ef26a4dfb831ef22a831ef1e52b0001ff115d9f11977dfdb20ffbdd1b2db20f28c6b9b6b6631ef6b1b0e6bdbdb41f9bdb0e8b62f8b8bd0f5ed2dbdb33f90f221b0e26c37f1b2ff0f6c37f11b2f9c4c921ff0ffdbaf1a0df0b2b2a0dfb3fab6cb5f1250001ff1fdcdf5ccfda0f71f9ba2f8d2b980df8a2df980dfad0001ff4af6c560001ff1980df1abb5f200001ff8d0001ffe2f6c6ca0ffda0f6c8d2b880df150001ff880df6cb7fe2f6c6ca0fb14df6cfd71f6c9d0c2d91a2df 25))) (by decide +kernel)
def Zfk : List Zj := Zm Ze 256 8 [0x408380c101911,0x408340c101911,0x4082c140c101911,0x42008140c1911,0x4082c140c1019b5,0x42008340c18be,0x4202c140c18be,0x4e408140c10be,0xc4042008140cbe,0x42008340c1882,0x4202c140c1882,0x4081ca00c1081,0x81c34a81082,0x460081c140c1175,0x460081c14701175]
set_option maxHeartbeats 0 in
lemma ZmT : Zd Zg Zfk := capStep Zp (Zl 284 573 0 (Zb Zh 110 (unW 0x2020001ff025e0001ff10f12da110f60e0279df279df2c2e056f009bdbf0fb48f7731ef620001ff00f43df0c3f0e0bf1df56f48f56feda10001ffd50dfd00001ff38f260df7f1df538f56fa2fda2df38f56f6c0001fffbfbccf831effaf2e528f9bf4ddf9631ef267df8631ef16a4df424df534f110931ef977dfc5ffb9bf5ff831efc5f22dd831eff5fc831ef6b6631ef424df6b6ba831efc5f50f41f58e2df8bc5fd831eff5fc831ef8be831ef424df8b8ba831ef 23))) (by decide +kernel)
def Zfl : List Zj := Zm Ze 256 8 [0x408480c10191e,0x4202c140c191e,0x45008140c191e,0x4e408140c111e,0x4083824101886,0x4200814241886,0x42008380c1886,0x420380c1886,0x42008980c1886,0x42008340c1886,0x4202c140c1886,0x45008140c1886,0x46c08340c1086,0x4e408140c1086,0xc4042008140c86]
set_option maxHeartbeats 0 in
lemma ZmU : Zd Zg Zfl := capStep Zp (Zl 284 573 0 (Zb Zh 66 (unW 0x20fc10001ff9631ef860df681dff831eff5fdcedfc831eff5f267df3afde2dff5f002df3af47f28fdcedf2b3af47f28f267df3afae2df8b267df121df3af8bbaf8b28f7c0001ff28f860df28f424df8bb0f9d3af47f267df3afc60001ff9c0001ff267df3af46fbf2dff5f581dff831efdcedf140001ff0f2dfff1df140001ff37fac0001ffdcedf140001ffd4f9f2df 18))) (by decide +kernel)
def Zfm : List Zj := Zm Ze 256 8 [0x8342410189e,0x82c142410189e,0x420081424189e,0x42008380c189e,0x42008980c189e,0x42008340c189e,0x4202c140c189e,0x45008140c189e,0x4e408140c109e,0x408480c10d41a,0x4202c140cd41a,0x45008140cd41a,0x420380c541a,0x42008340c541a,0x4202c140c541a]
set_option maxHeartbeats 0 in
lemma ZmV : Zd Zg Zfm := capStep Zp (Zl 284 573 0 (Zb Zh 67 (unW 0x402df480df383f480df521df8b480df0b480df8b39d8bf92df83f302dfe10001ff3e0001ffd10001ff003df781df9af2bfdfc6f3e2dfdc8df9af102dfc6f8bfdaf9afc6f8bfdaf9afc6f1bf9afc6f1bf9af8bc6feaf56bf9afc6fc6fdb5c0001ffdc8df2bfdf0bc6f2c6f2dbef2dfcbdbcbdbcb 15))) (by decide +kernel)
def Zfn : List Zj := Zm Ze 256 8 [0x8342410641a,0x82c142410641a,0x408145c24641a,0x420081424641a,0x42008380c641a,0x42008340c641a,0x4202c140c641a,0x408480d04101a,0x534081504101a,0x40838dc58101a,0x40814a858101a,0x408348858101a,0x474083458101a,0x48c081458101a,0x408140ce81019]
set_option maxHeartbeats 0 in
lemma ZmW : Zd Zg Zfn := capStep Zp (Zl 284 573 0 (Zb Zh 69 (unW 0xcbed8ccfcb35f803df1cb6dedfcb1cb1640001ff061df64f9fbdf309f9fbdfb57df09f32f08fb3f8b57df538f9fbdf09f7cfb23df502dff00001ffb3f2f0001ff83ff00001ffb3f2f0001ff83f58bc00001ff54f0001ff83fd00001ff4f0001ffb3f8a00001ffdbabfdc8df0ba00001ff22db5dbc2fdbb03dfdb2 16))) (by decide +kernel)
def Zfo : List Zj := Zm Ze 256 8 [0x4081584241019,0x40839a824101a,0x40838dc24101a,0x40814a824101a,0x408345c24101a,0x408348824101a,0x46c083424101a,0x420083424101a,0x47c083424101a,0x474083424101a,0x46c2c1424101a,0x4202c1424101a,0x47c2c1424101a,0xf4081424101a,0x4f4081424101a]
set_option maxHeartbeats 0 in
lemma ZmX : Zd Zg Zfo := capStep Zp (Zl 284 573 0 (Zb Zh 69 (unW 0xe10001ff291dfe03df4d2b191df630001ffc03df0b40b9d0bf21df802df64f623dfe21df702df403df83fd21df3bf2b54db21df4d64f423dfa21dfd1f4d303df83f921dfe03df4d2bf5f821dfb03df721df21f203df2772dfb03dfb3f838f182dfadad2baf26dedf10fb9f2733df80e215f828 15))) (by decide +kernel)
def Zfp : List Zj := Zm Ze 256 8 [0x4e4081424101a,0x4c081424101a,0x44c081424101a,0x48c081424101a,0x4600814700c1019,0x4083a1c0c101a,0x4083a680c101a,0x408398c0c101a,0x8358c0c101a,0x82c158c0c101a,0x40839a80c101a,0x40816f40c101a,0x40835200c101a,0x40838a80c101a,0x834a80c101a]
set_option maxHeartbeats 0 in
lemma ZmY : Zd Zg Zfp := capStep Zp (Zl 284 573 0 (Zb Zh 79 (unW 0x872df8c830df2c20f8cb03df1e2c830df2c4f830dfadb3f383f2ced83f8282dfad3ad660df35dc8dfcb8c660df6dcb8ccb923dfcb2660df2ed660dfad3ed3982df53863f47f42f2df250001fffa0001ff4d0b940001ff961dff03df4db3f2b861df630001ffd03df0b40b9d0b920001ffce0001ff0b4d2b2bfdf 16))) (by decide +kernel)
def Zfq : List Zj := Zm Ze 256 8 [0x40834a80c101a,0x82c14a80c101a,0x46c2c480c101a,0x4202c480c101a,0x4e408480c101a,0x45008480c101a,0x46c2c380c101a,0x4202c380c101a,0x4f408380c101a,0x4e408380c101a,0x44c08380c101a,0x48c08380c101a,0x408a00c1019,0x4f409f40c101a,0x4e40abc0c101a]
set_option maxHeartbeats 0 in
lemma ZmZ : Zd Zg Zfq := capStep Zp (Zl 284 573 0 (Zb Zh 73 (unW 0xc2fd6f491dfc2fd6fd0fdb4bdb3dd0fdbdb71f7bfdbdb3dd0fdbe4f57fbbfdb3d39f160001ffdbd0fdb36fccfdb3df90001ff1f2df350001ff34f4bad3060001ff4b0bb3f3c2f4b3600001ff4b0b358bc02dff3f981dfd6fb02df003dfa02df70f830df30ddc8df431dfa72dfb03df2b3f2c 15))) (by decide +kernel)
def Zfr : List Zj := Zm Ze 256 8 [0x46c2d880c101a,0x4f409880c101a,0x44c08e00c101a,0x48c09400c101a,0x46c2c340c101a,0x4202c340c101a,0x5cc08340c101a,0x4d808340c101a,0x4f408340c101a,0x4e408340c101a,0x5d008340c101a,0x44c08340c101a,0x4b408340c101a,0x48c08340c101a,0x47c08340c101a]
set_option maxHeartbeats 0 in
lemma Zna : Zd Zg Zfr := capStep Zp (Zl 284 573 0 (Zb Zh 48 (unW 0x54b264f2c350001ff34f4b22c4b5dc61df4bf03dfb3f2c4b5d37f4b2c691df4be03df2c4b5d4b5d583ff02df2b350001ff361df4dd23dfb61dfd03dfb3f2c700001ff4b0b3e02df770df 10))) (by decide +kernel)
def Zfs : List Zj := Zm Ze 256 8 [0x5b8082c140c1019,0x5cc2c140c101a,0x4d82c140c101a,0x5d02c140c101a,0x4b42c140c101a,0x47c2c140c101a,0x46d4c140c101a,0x4214c140c101a,0x77808140c101a,0x77c08140c101a,0x66c08140c101a,0xc4f408140c101a,0xc44c08140c101a,0x46008b80c1019,0x40a040c101a]
set_option maxHeartbeats 0 in
lemma Znb : Zd Zg Zfs := capStep Zp (Zl 284 573 0 (Zb Zh 75 (unW 0xa31df5b10001ff140001ff8b5af6dad0b41f9d0b8b5cf439df439df8b24bdb4b63f63f3d3b2567f67fb7f3b00f5af2613dfb631ef29f0bb3f9afe631ef50f0b9affb4b3fb56f4b3b20001ff4b3583f0f1df2bf5f931df564f0d5ab5ab5ab112dfabaaffbf23df1 13))) (by decide +kernel)
def Zft : List Zj := Zm Ze 256 8 [0x409b00c101a,0x4600814701019,0x4202c140d041a,0x420380c581a,0x42008340c581a,0x4202c140c581a,0x4200814dc581a,0x42008340d241a,0x4202c140d241a,0x42008340c241a,0x4202c140c241a,0x4200815a8241a,0x4200814dc241a,0x408145ca8241a,0x408385c241a]
set_option maxHeartbeats 0 in
lemma Znc : Zd Zg Zft := capStep Zp (Zl 284 573 0 (Zb Zh 84 (unW 0x3dbc0001ff3d9d0bad3dadb72df123dfb3f382df81f81fd31df022df4addf0dc31df4addf2cf12df48f56f48f56fe13df09f38fe12dfb80df09f43edf2bb80df09f2bb31df720001ffb80df9d7db80df9db0fe13df9dd12df760001ff09f23bdbdbcbcb25d8f97f3b48bf277fff0001ff25810001ff340001ff6b56f6baaf28c9fbdf433df6b287f38f42f6b 18))) (by decide +kernel)
def Zfu : List Zj := Zm Ze 256 8 [0x408345c241a,0x4082c145c241a,0x4200838241a,0x4200898241a,0x4200834241a,0x450082c14241a,0x420082c14241a,0x4202c14241a,0x204c0814241a,0x4204c0814241a,0x4500814241a,0x4fc0814241a,0x4200816181a,0x4200815541a,0x42008161c0c1a]
set_option maxHeartbeats 0 in
lemma Znd : Zd Zg Zfu := capStep Zp (Zl 284 573 0 (Zb Zh 119 (unW 0xa82df9d0001ff2b57d2b2b7d7d2b7d2bec2df9d2b2b9d9d56f2b81f541df720001ff9d9b8d0001ff9d9d81f090df81f2bcc2df0b2bdc8df2b0e0bdc8df450001ff071dfb3f9b2b323df0cf61df620001ff4c9d223df0e9d341df2b4c222df520001fffb6aedf2b0c0c77fff2df241df422df0c0c141df322df2b0c041df2b620001fffb2b0c0c24f6b0001ff0c0c5b7f9d0c0c9d9d0c0c3af9d0c0c9d9d0cbf2dff31df122df3d623df0b8e31df3dcb3d50f423df42f3dcb3d2 24))) (by decide +kernel)
def Zfv : List Zj := Zm Ze 256 8 [0x4200816680c1a,0x42008158c0c1a,0x4200815a80c1a,0x4200838dc0c1a,0x4200834dc0c1a,0x4202c14dc0c1a,0x4082c15980c1a,0x40838cc0c1a,0x40834cc0c1a,0x4082c14cc0c1a,0x408385c0c1a,0x408345c0c1a,0x4082c145c0c1a,0x450082c480c1a,0x420082c480c1a]
set_option maxHeartbeats 0 in
lemma Zne : Zd Zg Zfv := capStep Zp (Zl 284 573 0 (Zb Zh 73 (unW 0x5c22df70f841dfa22df3d0d38741df3dcb3d2c2c56f42f42f3d2c8c3d23d1d2df3d7d3ad33d3ad922df690dfab3cbcb690df5d42f690df641df0d2df690df7d3ad690df822dfb23dfab3722df538f538fa0fe13df424df38fed7d2b81f682df5923df7d2b882df 13))) (by decide +kernel)
def Zfw : List Zj := Zm Ze 256 8 [0x4202c480c1a,0x45008480c1a,0x450082c380c1a,0x420082c380c1a,0x4202c380c1a,0x4204c08380c1a,0x45008380c1a,0x4204c08e00c1a,0x450082d9c0c1a,0x420082c980c1a,0x4202c980c1a,0x450082c340c1a,0x420082c340c1a,0x4202c340c1a,0x4204c08340c1a]
set_option maxHeartbeats 0 in
lemma Znf : Zd Zg Zfw := capStep Zp (Zl 284 573 0 (Zb Zh 85 (unW 0x371dfb3f2b2c323df2b4c732df7d2df0c70f2b0c570f6c9b2bd6f0c9b432df6d2dfb7f6aedf0c70f0cb14df0c9bf3f6c332df0dd6f271dfb3f0cfbf0c5d2df7dd6f330bd6f171dfb3ff3f6c9d0c4cf22df4d2df0c70fb0f70f0c9d0c8b56c032dff3fd6f0c3d2df6c0cd6fd6f0c4cb22df0bf0c49f0c9f2df0c 16))) (by decide +kernel)
def Zfx : List Zj := Zm Ze 256 8 [0x45008340c1a,0x4742008340c1a,0x420e42c140c1a,0x4506c2c140c1a,0x4204c2c140c1a,0x534202c140c1a,0x474202c140c1a,0x450094c140c1a,0x420094c140c1a,0x4214c140c1a,0x610092c140c1a,0x420092c140c1a,0x4212c140c1a,0x450f408140c1a,0x420e408140c1a]
set_option maxHeartbeats 0 in
lemma Zng : Zd Zg Zfx := capStep Zp (Zl 284 573 0 (Zb Zh 65 (unW 0x37f2b6cdcedfa20001ffd6f0b2b4ced4ab2b12f0c2b50c6cc2f2b0c2b4c3f1df9d2dfabfdcdf2b0c0c2b6a4df50c6c0bf2bd6f50c09fe32df0c09f471dfd32dfb3f0c523dfc32dfabe81dfb32df0cdcedf6c09f2b8d2df5d2cd6f2bd6f 12))) (by decide +kernel)
def Zfy : List Zj := Zm Ze 256 8 [0xc4204c08140c1a,0x4238008140c1a,0x48c2008140c1a,0x2f8042008140c19,0x5448c08140c1a,0x4201c480c10d6,0x45008b0140cd6,0x4081c140ce81055,0x4081ca00c1055,0x460081cb80c1055,0x460081c14701055,0x4081c345c2456,0x420081c342456,0x4081c345c0c56,0x4200840340c56]
set_option maxHeartbeats 0 in
lemma Znh : Zd Zg Zfy := capStep Zp (Zl 284 573 0 (Zb Zh 64 (unW 0x269df5269df0269dfb41df269df02243f63f59f59f7b0001ff1e0001ff60f0c3f0b0df060fa01a8831ef83f020001ff003dfaaf661df10f0b51033df12b12b0c0c12b1e17c1aafed7dab6c2b09f7cf2b6cb631ef9d0001ffb3f9d9af 12))) (by decide +kernel)
def Zfz : List Zj := Zm Ze 256 8 [0x460081cb80c1179,0x460081c14701179,0x4081cb80c1271,0x4081c14701271,0x420081c340d3a,0x81c345c241066,0xb4081c34241066,0x20081c34241066,0x7c081c34241066,0x202c1c14241066,0x7c081c340c1066,0x408145cc02466,0x81c345c2466,0x408140ce9d811,0x408140dd811]
set_option maxHeartbeats 0 in
lemma Zni : Zd Zg Zfz := capStep Zp (Zl 284 573 0 (Zb Zh 103 (unW 0x2005000f500fe0df0440e01e17121efee10e0a0040040e07121efaa01cbc631efc631ef0032f02eddf1e02eddfc631efc33dfb3f85064f410001ffde0001ff5064f310001ff20269dfee0001ff50210001ff2840001ff2eddf269df0e0204207263f02b7f000f207b2259f09cf60cf259f63f09cf6cf2df 15))) (by decide +kernel)
def ZfA : List Zj := Zm Ze 256 8 [0x46008140d7c11,0x4600814717c11,0x4201c480d0412,0x4081ca00c5811,0x81c34a85812,0x4081c140f8411,0x460081c1471e011,0x4601c1471e011,0x4081c380ce811,0x4081c340ce811,0x420081c140ce811,0x4081c1470e811,0x4081c1488e811,0x474081c14e811,0x40814a8c02412]
set_option maxHeartbeats 0 in
lemma Znj : Zd Zg ZfA := capStep Zp (Zl 284 573 0 (Zb Zh 148 (unW 0xc72df5cb0001ff0a64fdbf0ea064f44aae4ddf54aa0adbfa11a0a0cf1a10070dbf00420cb02cb018fae4ddf41160001ff1cb005c00adbf56b00cbcba6b0ebadbf0c4f8b0e09cf330001ffa8b0e063f63fdbf00cb63fec0001ff4063fcbce0dfcb4dbf4111e414e0340001ff0e09bdbf0e0c3f0e0cb0001ff340001ff37ffa0001ff06af6e04027121ef2fbf0430001ff3e0a1017121efa1fbfa2f2df 20))) (by decide +kernel)
def ZfB : List Zj := Zm Ze 256 8 [0x408345cc02412,0x40838c02412,0x40834c02412,0x4082c14c02412,0x40838ec2412,0x40834ec2412,0x4081c35902412,0x4081c35202412,0x4081c356c2412,0x81c345ca82412,0x81c34a82412,0x40840382412,0x4c081c382412,0x4c081ce02412,0x204c081ce02412]
set_option maxHeartbeats 0 in
lemma Znk : Zd Zg ZfB := capStep Zp (Zl 284 573 0 (Zb Zh 62 (unW 0x971df18f269df223df871df4e0d03df2e00b40f54f54fade72df5e0b03df0e0d72df18f123df001e52e731efa2a22ae731efaaadf41df842df25fe41df2225f225f2225fb82df25f25f0badd41dfa0fc33df42f2 11))) (by decide +kernel)
def ZfC : List Zj := Zm Ze 256 8 [0x40840982412,0x4c081c982412,0x4200840342412,0x40840342412,0x4c081c342412,0x204c081c342412,0x4fc081c342412,0x4082cb0142412,0x408b0142412,0x4082c40142412,0x4202c40142412,0x4c0840142412,0x44c0840142412,0x40b88142412,0x204c2c1c142412]
set_option maxHeartbeats 0 in
lemma Znl : Zd Zg ZfC := capStep Zp (Zl 284 573 0 (Zb Zh 65 (unW 0xe71dfc42df523df22bb86afd71df843df54fc71df743dfbb40b951dfb42df2b851dfa42df54f0e20b8751df942df40f651df020269df423dfb71df18f0269df323dfa71df5e0f03df0fb2254f54f22551df843df54f269df2b2e00b40f54fbb54f0b 13))) (by decide +kernel)
def ZfD : List Zj := Zm Ze 256 8 [0x4fc2c1c142412,0x40840178c12,0x40840155412,0x4c081c155412,0x420601c14700c11,0x4082c16400c12,0x40839640c12,0x40835640c12,0x4082c15640c12,0x40838c00c12,0x40834c00c12,0x4082c14c00c12,0x4081c49980c12,0x4081c356c0c12,0x170081c34a80c12]
set_option maxHeartbeats 0 in
lemma Znm : Zd Zg ZfD := capStep Zp (Zl 284 573 0 (Zb Zh 61 (unW 0xf72df00d51df097fb23df525f26b25f25f24b25f8b25fad41f33152df7e0df26b7e0df7e0df24bc51df8b7e0dfad41f3052dfa0f6cbe4f0b0001ff7f2df00332232822bb71bdf28b51dfd42df623df 10))) (by decide +kernel)
def ZfE : List Zj := Zm Ze 256 8 [0x4081ca0880c11,0x4082cb0480c12,0x45008b0480c12,0x408b0480c12,0x4082c40480c12,0x4202c40480c12,0x4082cb0380c12,0x408b0380c12,0x4082c40380c12,0x4202c40380c12,0x44c0840380c12,0x420081ca00c11,0x474081ca00c11,0x44c0840e00c12,0x4082cb19c0c12]
set_option maxHeartbeats 0 in
lemma Znn : Zd Zg ZfE := capStep Zp (Zl 284 573 0 (Zb Zh 87 (unW 0x952df40f081dfc2f60fe1f0aa6f0df060fafd6f0dfaa24ff90001ff820001ff60f0dcc3f5d1fec0dfec0df01cdc60fdcdca021fdcd1fe4fec0df413dff71df70fbb5f3f570f40f8b40f0b41f33540f570f260001ff40ff90001ff0e40f4b40fd6f352df60f0a5afd450dfa060fa1b0001ff450dfa4af48f7731ef5f2df 16))) (by decide +kernel)
def ZfF : List Zj := Zm Ze 256 8 [0x4082c40980c12,0x544081d400c12,0x4082cb0340c12,0x408b0340c12,0x4082c40340c12,0x4202c40340c12,0x44c0840340c12,0x570081c340c12,0x46c2cb0140c12,0x4600950b80c11,0x40950b80c11,0x42060081cb80c11,0x420601cb80c11,0x4600950147011,0x40950147011]
set_option maxHeartbeats 0 in
lemma Zno : Zd Zg ZfF := capStep Zp (Zl 284 573 0 (Zb Zh 136 (unW 0x2020420bd0b11dfb11df040e0404200204224240021e0b11df5e028d0001ffa20001ff661b69be4f1cdc60fdc1b8d4af1b540001ff60a0001ff7c1c31f63f7c160001ff202000f20097fdf63f97fdf00f020bd0a0a0e0207c2200f202a1e0b11df0063f63f2e025d0001ffcf2df462dfc6f07b0181df2c843df52b570f26b40fa7f24b162df40fe51df08c04eddfd23df0a52df70f 19))) (by decide +kernel)
def ZfG : List Zj := Zm Ze 256 8 [0x42060081c147011,0x420601c147011]
set_option maxHeartbeats 0 in
lemma Znp : Zd Zg ZfG := capStep Zp (Zl 284 573 0 (Zb Zh 23 (unW 0x66469bf6f1bdcdccb8dcc67f1b1bf220001ff619f40dc4533df 4))) (by decide +kernel)
set_option maxRecDepth 16384 in
def Zwh : List Zj := (((((Zig ++ (Zih ++ Zii)) ++ ((Zij ++ Zik) ++ (Zil ++ Zim))) ++ (((Zin ++ Zio) ++ (Zip ++ ZeJ)) ++ ((ZeK ++ ZeL) ++ (ZeM ++ ZeN)))) ++ (((ZeO ++ (ZeP ++ ZeQ)) ++ ((ZeR ++ ZeS) ++ (ZeT ++ ZeU))) ++ (((ZeV ++ ZeW) ++ (ZeX ++ ZeY)) ++ ((ZeZ ++ Zfa) ++ (Zfb ++ Zfc))))) ++ ((((Zfd ++ (Zfe ++ Zff)) ++ ((Zfg ++ Zfh) ++ (Zfi ++ Zfj))) ++ (((Zfk ++ Zfl) ++ (Zfm ++ Zfn)) ++ ((Zfo ++ Zfp) ++ (Zfq ++ Zfr)))) ++ (((Zfs ++ (Zft ++ Zfu)) ++ ((Zfv ++ Zfw) ++ (Zfx ++ Zfy))) ++ (((Zfz ++ ZfA) ++ (ZfB ++ ZfC)) ++ ((ZfD ++ ZfE) ++ (ZfF ++ ZfG))))))
set_option maxRecDepth 16384 in
lemma Zz : Zd Zg Zwh := (Za (Za (Za (Za (Za ZoW (Za ZoX ZoY)) (Za (Za ZoZ Zpa) (Za Zpb Zpc))) (Za (Za (Za Zpd Zpe) (Za Zpf Zms)) (Za (Za Zmt Zmu) (Za Zmv Zmw)))) (Za (Za (Za Zmx (Za Zmy Zmz)) (Za (Za ZmA ZmB) (Za ZmC ZmD))) (Za (Za (Za ZmE ZmF) (Za ZmG ZmH)) (Za (Za ZmI ZmJ) (Za ZmK ZmL))))) (Za (Za (Za (Za ZmM (Za ZmN ZmO)) (Za (Za ZmP ZmQ) (Za ZmR ZmS))) (Za (Za (Za ZmT ZmU) (Za ZmV ZmW)) (Za (Za ZmX ZmY) (Za ZmZ Zna)))) (Za (Za (Za Znb (Za Znc Znd)) (Za (Za Zne Znf) (Za Zng Znh))) (Za (Za (Za Zni Znj) (Za Znk Znl)) (Za (Za Znm Znn) (Za Zno Znp))))))
def Ziq : List Zj := Zm Ze 256 9 [0x408140c101969,0x408140c101ae1,0x408140c1019dd,0x4081c140c5811dd,0x420081c140c11dd,0x420081c140c1255,0x408140c1018bc29,0x408140c10188029,0x4081c380c108029,0x4081c340c108029,0x420081c140c108029,0x4081c1470108029,0x4081c1488108029,0x474081c14108029,0x4081c140c117429]
set_option maxHeartbeats 0 in
lemma Zpg : Zd Zg Ziq := capStep Zz (Zl 284 887 0 (Zb Zh 380 (unW 0x21c24a1f1231df16f13fcdfec41677d1df13c921df11fc7b6617b453df1220170e1504a1f545940e75b045b4a2e21df09a1f1952fc2bdf52fc2bdf52f52f19d5df52f0e75b15b0952f0e120070a1f020072e1df7270702020717b950fc2bdf2127b7b5c00031dfa1f2252f1b41ef260e08c1df05d07b7b6bfc06b007beb4ca1f7bed0bbdf52f1b41efe21df0eb1c1dfebf4feb7b7b86f253df7b008b0eb2fb84250001ff52f1b41ef0e12847f86d83c3c2211282fb84fb1d9f2107fbc41ef13b28847f86d6d88221e12861b1b95921b91c960fdc1b9cb9b1b91b11b1b161b1b1e11b91c960fdc1b9411221df1192e1cbce0dfcb4a1f6cb417c60f044911e4c34dfcb4123b23b3b7cdb3d23b3b1e40e150e13fcdf1406fe123b23b3b00fdb3d23b3b1e4115ae100fde123be7f23b3ba7fdb3dd3f23b3b4cb43d25a41ef1551a7f1412cdcdf3b8a41ef1551a7fa7f1432f1e13b23b3b23b3b2213b2 44))) (by decide +kernel)
def Zir : List Zj := Zm Ze 256 9 [0x4081c1470117429,0x4081c140c139029,0x408140c10188429,0x408140c10189c29,0x408140c12e41829,0x408140c10541829,0x408140c10641829,0x408140e74101829,0x408140c58101829,0x408140c24101829,0x4081424101829,0x40814700c101829,0x40814dc0c101829,0x40814880c101829,0x408380c101829]
set_option maxHeartbeats 0 in
lemma Zph : Zd Zg Zir := capStep Zz (Zl 284 887 0 (Zb Zh 426 (unW 0xd0fdb0e4bd0fdbdb03f940001ff0e4bd0fdb49f84f5bf0e4b1bf8afdbd0fdb39f08f4b4b24f621dfdbd0fda3df4bdb4b4bdbdbd0fdbdbd0fdbdbd0f55959fd94b2d2af499555df52f1b41ef141cd93b9244141cb7bf2cb4cb6d4bcbcb4593c14d5fd5f266df07fbc41ef1cd43b4241d5f13bdb84cb6d4b23b4cb43d9c0001ff91423b4921df4142693df3b23b3b253b210f3b4d3bdbdb4d7bf8db822a5f7bf2db2c8f10f83b222d2db2cb83b23b3b23b3b23b223b25c2f3b4ddb2560001ff8db8c2f86d84bf050001ff86b0001ff8983bcb8cb83b3b80e3bcbed8450001ff286d8a9f3af471df898cb94fcbcb8cbcb283df8cb8442db219294b98990e23b1212db22c50001ff24f16d14813c1220e1912fb29b216d1481cc41ef3c12212112db28af124f26d4b4893c3b22d5f2213b122db2c50001ff3b21d5f4bf16d148221e122fb2fbf0f2117fdc41efcc41ef0e5dfd5f3b2116d148221e121007aa1f227023c34f10fc7b6707010100121c24a1f20331df16f23fcdfec02673e1df22a21df225b0553df22020626 50))) (by decide +kernel)
def Zis : List Zj := Zm Ze 256 9 [0x408340c101829,0x4082c140c101829,0x46008140c101829,0x46c08140c101829,0x42008140c101829,0x47408140c101829,0xc408140c101829,0x408b80c101829,0x4081470101829,0x42008140c1829,0x408140e74125829,0x408140c125829,0x4081c140c10d429,0x4081c140c58105429,0x4081c140c24105429]
set_option maxHeartbeats 0 in
lemma Zpi : Zd Zg Zis := capStep Zz (Zl 284 887 0 (Zb Zh 467 (unW 0x20f30ff40001ffa7bb1df7ec41efecec7024df0e013c1fc7b07100102003b000fdb003b040e09191919121dd100f14113c1023b003b0e0110110e01022e09003b10199b2b59bb0f56c956cb0f2d6c2b9b59e8f44f5bfb0f6c6c0001ff2b2d9c240001ffb0f6ccc0001ff4c9320001ff2b2db4f2bfbb0f2bf2f7b0001ff2bd8fe10001ff2b23b23b3bcddb3d3b3b4cb43d2235f52cd2423b221c0001ff2cd24a21df2fc3df3b23b3b223b223b223b4b4b6ddb6d23b3bcdcb6d6d22e4f526d3fcdf2cd23b22961df26d2cd2cc3df3b23b3b223b223b223b23b3ba7fdb3d23b3b4cb43d2139fcc1a7f14145fe2f1a7fa7f140cf0e13b23b3b23b3b22113b2112fbe2f4cc6d4b44bfda0f240001ff49197f0e41442cd0e49fd4ccc94b94b21ff0f989571f96c9a40001ff20f93b92ededac0001ff9640001ff12b12cc4c56d4b4c4b94f21fb9f4894f0e9c3c9ccc41effb17fdc41efcc41ef9cf3bc30001ff2ededccf113b23b6d4bdb4bdb3b48912d03ffd3ba5f5050001ff1761df55f55f250fdb3bdcf693df1e3b23baa41ef3bdb6d4bdb4bcc3b840001ff483b519f8af2d19f913b20f35f123e3b23b0e4b2cc3b46f3beafcb4b4b3b22b5f8d24b4b20f23b22dcf20e4bcb23b26d4b3b3b223b223b2 58))) (by decide +kernel)
def Zit : List Zj := Zm Ze 256 9 [0x4081c1424105429,0x4081c380c105429,0x4081c340c105429,0x4082c1c140c105429,0x460081c140c105429,0x420081c140c105429,0x4081cb80c105429,0x4081c1470105429,0x460081c140c117829,0x4081c140c117829,0x4081c140c12ec29,0x4081c140c127029,0x4081c140c113829,0x4b4081c140c106429,0x420081c140c106429]
set_option maxHeartbeats 0 in
lemma Zpj : Zd Zg Zit := capStep Zz (Zl 284 887 0 (Zb Zh 244 (unW 0x10030001ff610125d0001ff211b41ef61713c61ffc7b47b61f221010e021023c931df10fc7b070155f1fb00b24df0010259f230f2613c1fc7b476101e206259f214d0001ff16f13fcdf46166113cb20001ff11fc7b4755f17c7c24420101e159f01cf6731df55ffb8d6259f0e260225b00234f0e221f206259f223fcdf6022fc60fa034f0e2a24df206143fbc0001ffd31df21143f55ffb324df55f243f10f2d661243f43f5250f2266205d243f7ba06b226b0643f59f43fcc0001ffc31dffc41ef60f0f4ffa0df68f7baeb8b124df43f59f59f8b060f558f50f2caf59f30f2ccf60225b0f91df71e206 30))) (by decide +kernel)
def Ziu : List Zj := Zm Ze 256 9 [0x408140d7c1029,0x40814717c1029,0x4081c380c581029,0x4081c340c581029,0x420081c140c581029,0x4081c1470581029,0x4081c1488581029,0x474081c14581029,0x4081c140de01029,0x4081c1471e01029,0x4081c140ce81029,0x420081c140d241029,0x81c340c241029,0x82c1c140c241029,0x420081c140c241029]
set_option maxHeartbeats 0 in
lemma Zpk : Zd Zg Ziu := capStep Zz (Zl 284 887 0 (Zb Zh 420 (unW 0x5cb45f0a797910001ff658f002f00a0e0a0e05cb0001ff0ec00aa41ef1cf500001ffa036f060e061bcb02f02f002f1b08af5c5c01b5c5c002f05c02b0001ff5c05c068f0057f6bf1b020001ffcb02f0560001ff5c5c0fc0001ff5c0060660605c0e066cb09eafcb007aa1f70ec3cf81df10fc7b6707cba010cb0cb5b0e0244df7070cb0cbce0dfcb74fecca41efa1fec6713f25b0cbecfd1df2520f04f1f244dfcb0640cbce0dfcb74fecca41efa1f673c1fc7b66ec7cbec9155f55f04f1fec7cb76450ec74fa1fd9adf5ec999df4d0001ff775bece9f141df7074f45b444df7a45bcf0eca1fec775b041df745b0ec344df7a40070a1f00713f707cb0ed1df7040244df7074cb018fece9fd61dfcb144dfcb005c009ba1f60e05d007bcbcba50001ffab1df0cb00044df0e0cb0eb4ca1f00ebf4feb07bbcfc20001ffa50001ff9b1dfebbe0df20f0e0f34dfeb0ebce0df200bd0cda11df0bd0ec0ec002013f21531efcd0207e0001ff2cd0ec022a21df2834df02f1f0e042042200bd0cda11df00bd0ec40e02113f11531efcd1ec41217e0001ff1cd1ec411921df1734df02f1f00ec0e011011 53))) (by decide +kernel)
def Ziv : List Zj := Zm Ze 256 9 [0x4081c145c241029,0x4081c1488241029,0x81c34241029,0x82c1c14241029,0x420081c14241029,0x47c081c14241029,0x474081c14241029,0x420081c14700c1029,0x40814ec0c1029,0x4081c15200c1029,0x4081c14cc0c1029,0x4081c14a80c1029,0x4081c145c0c1029,0x4081c38880c1029,0x4081c34880c1029]
set_option maxHeartbeats 0 in
lemma Zpl : Zd Zg Ziv := capStep Zz (Zl 284 887 0 (Zb Zh 467 (unW 0x4faa6cc0aa4c5d57f2aa7be2fa5c4c0001ff2a2c910001ffa52f1b41ef28c5b06a6a8ca60f0a4cf4f19f150dfaa7ba4c0001ff150dfa19f52f1b41efe21df41f374dfaa01ca60fa73f558fdd04f5b73f6094c3c45f19fc7b0e75b1e70f6f930001ffcb95b0e745b019104f09058f160001ff0e0bd1df03c1fc7b2e0707410001ff71040e045dd609cec3ceb0001ff19fc7b0e7ec41ef610001ffcb9ec41ef45b069624f9536f603c1fc7b1d0001ff47810001ff714f1f06ec42a25acde4fa2113f1cd12d1f848484891919113c198a2f1fa2211ec48911400cb97f47daf231df6864df6a0f0aa58fa2ad0001ffa5b5b1ca0a775ba2c10001ff70645b446fb0cc9b08d58fc3f230fc7f01f5b5b1c80f030f80f74f7ca41ef75b7e0001ff230fd10001ff706001f5b01f01f6fb04c9b1b9b58fc3f54c27cf1b06f5b1cdc0dcdaf7a5f76fd10001ff061b61b76f1e1bbd58f1b0acac0002fac1c01b09b20f0cc001b0e09bb5feaf1e0001ff01b620001ffbdac050f0066000e61e0661bbd02f02f1c02f1b1c55c1b5c02f5c39fdaf1b620001ffbd02f1ced5c7e6a58fcca5ba60a9ba7af2a5b0775b420001ff745b06a644558fe8f04f5b73f6003f9bc3f52f2f5b0775b036fc8fcba5f5b0e704f5b0604f604f004f 59))) (by decide +kernel)
def Ziw : List Zj := Zm Ze 256 9 [0x420081c380c1029,0x474081c380c1029,0x420081c980c1029,0x420081c340c1029,0x474081c340c1029,0x4600950140c1029,0x40950140c1029,0x4200840140c1029,0x40840140c1029,0x450082c1c140c1029,0x420082c1c140c1029,0x4202c1c140c1029,0x42060081c140c1029,0x4d8081c140c1029,0x4204c081c140c1029]
set_option maxHeartbeats 0 in
lemma Zpm : Zd Zg Ziw := capStep Zz (Zl 284 887 0 (Zb Zh 371 (unW 0x9ab49f031f1b0001ff0bf1b6003cecfa8edf2dfc7b9b7ba8edf6e0001ff0e70d41ef9c61f0d41efb51df060ecf5bf2f1068dfb0001ff031fdc71fc71df655f10f194df660d18faa41ef1bdcdc44f1b97f0db5faba00001ff61b61bab0e1b61b24f0dc31ffa0001ffd20001ff661bab18f0dcfa0001ff0a20001ff62fd58f219c9c2dd40f00f36f40f00f1229fcb4cb414cb919c19c3c9c91912af221110f00f233f4291199ba0f58f9b92d940f36f6a1df9cb0e9c9521df92c2f110ff6f12021bd10bd000fb11df000f10bd040410021bc1df11831df100f141055f201110f00fbd00094df4bd0e0111e0b11df4e01cc1df731df55f55f0bd10f00f84df00bd649f0a01f5d26fa7ba7b30fa26f33fa5cfb0001ff26fa01fa277f031df0626f5ba8c662c01b1b5d51bf5d31f7b31f7b31f5df0f1b0a0001ffa02cb5f5d210001ff31f061b61b5d0e1b90dc9fbf9fc0df31f31fdc9031f0bffc0df901c960f1edc960fa9f0af4f4f0dfaadd4f0dfaabb0001ff49ff21df060f41ff74df0ea80f60f0dcf4f5a9f2bf2bf31fdcaeba0f31f44f49f2bf251df01cdc60fdcdce74df31f0edc 53))) (by decide +kernel)
def Zix : List Zj := Zm Ze 256 9 [0x44c081c140c1029,0x450081c140c1029,0x4b4081c140c1029,0x47420081c140c1029,0x794081c140c1029,0x8c081c140c1029,0x48c081c140c1029,0x47c081c140c1029,0x420601c140c1029,0x420081cb80c1029,0x420081c14701029,0x48c081c140c10d1,0x4081c140c10d1,0x4204c081c140c1069,0x44c081c140c1069]
set_option maxHeartbeats 0 in
lemma Zpn : Zd Zg Zix := capStep Zz (Zl 284 887 0 (Zb Zh 428 (unW 0xfbfd01b093f00dd0e02d1e0990baf066f01b99b2d02dcc8d1b01f013f013f409b0cd50cd009b04b4f048f0df0ec0001f0dd449b4cd0437f0e001f014f1f00ec0e014f9f4c0013f0e7f009b0e01d41ef00b4f3e0a0f0cc004004601b13f5fc0001ff21b5b1cdc0dc76f0cbe2f35f1bdcf331df061b65194df1b41b4601b4cf5ad0001ff25dfc1cdc60fdc1ba0e4f1ba61df061b65d84df1e1b6ab61b6ddfb0001ff1bdcdc1bd1f36f1b861df61b61b10fdc1b4bf864df1b1b6ec04c50f0f58f3c130f4e0001ff01f5bfc7b80f7b30f80f2e774f7ca41ef75b9130fd10001ff706001f5b0e01f07ab13f03c10d8f00fc7b07b00ac0001ff0e07070e001f091c00001ff00400403f013f013f404c0cd57f0cd00e4f04d30001ff048f0df0ec009b04f0001ff443b0001ff4cd04131df0e001f044f1f00ec0e04403c10f010fc7b07b0e0791b0099d0001ff97431fa7e9f39f01f6003c11bfc7bdc7bdc1b479c1410001ff06011b1b1609c63c6bf911bfc7b97bdc1b970e1f150001ff72f990019172f1b1b091b1bab3c1aa41ef0fc7b07b0cc0001ff0e079915c0001ff01b001b 52))) (by decide +kernel)
def Ziy : List Zj := Zm Ze 256 9 [0x420081c140c1069,0x4081c140c1069,0x4082c1c140c103045,0x4081c140c103045,0x4082c1c140c1045,0x4081c140c1045,0x4081c140c103195,0x82c1c140c1030ad,0x4081c140c1030ad,0x4092c1c140c1129,0x4081c140c1129,0x4081c140c108031,0x4082c140c101831,0x408140c101831,0x4081c140c10d431]
set_option maxHeartbeats 0 in
lemma Zpo : Zd Zg Ziy := capStep Zz (Zl 284 887 0 (Zb Zh 448 (unW 0x1e018fe8fab3e01011003b3b65f3b9bc0f23fddc0f3b9b5bf03f4c23fc0f3beaf5ddcc84f37f23fc0f84fc2f3baaf2de4fc7f23fc0f84fe2f940001ff3b3b03f23fc0f77feafcb0001fff0f19bb30001ffac0001ff1520001ff3bf9f93f9b523f52dc0fe8f03faaf5d1f7cf4cfd84fbafede4f35f940001ff3b1cf5a0f2de30001ff1e09ba1fd2f5ed52f1b41efc10001ff004c7e0001ff00ab1e0100110e066060b9adf13f40602cfcdac0cd00a941ef04040e06054c44fb4cd040e09941ef6014f1f2e0140e0b9adf13f002cf00ac00a941ef00fb4c0cc04040058fed1e0cca9f55f55f0bd911df0e0e00001ff660abab0078f2e04c0001ff058f0ed00ccb4f55f55f0411df3b0001ff0e0550001fff9f0abab0093f93f5e05ba0001ff0090f05941ef5941ef05af00a0d5fabd5f078f0e0a02faf1e129b7c7ccc7c112cc0e411445e1c2f0e17c01fe1fa41eff9ff8f193f9b57c59b82f54c2f0fbbce1f1015fafc7f311df0fbfbfafed84f259b10f02dbc9bfaf5311df037f22f8f17c7cd1f82f4060001ff33fdd060ababfb6abfaf78f23fd12df03c2dfa8d04c04c8bf21b0001ff0ab72f78fa1b01b01b66f02d07d0df9b01b00cc0a0a0e09094c9ccf66f9090e01b0166f2d2e011b90594c966f59cc909bcc90baf66f9691bfb13bf1 60))) (by decide +kernel)
def Ziz : List Zj := Zm Ze 256 9 [0x4081c140c105431,0x4081c140c106431,0x4081c140dc41031,0x4081c140d041031,0x4081c140c581031,0x4081c140c241031,0x4082c1c14241031,0x4081c14241031,0x4081c16140c1031,0x4081c14880c1031,0x4082c1c480c1031,0x4081c480c1031,0x4082c1c380c1031,0x4081c380c1031,0x4082c1c340c1031]
set_option maxHeartbeats 0 in
lemma Zpp : Zd Zg Ziz := capStep Zz (Zl 284 887 0 (Zb Zh 390 (unW 0xf9f1b1e0e0f3e0fb9cf0daf00bd0900001ff1c1c01c0b9adff3fbc0e0f0f3f00ac0a0a0e0f001c057b0001ffbcf3fdaf401dfe0f0a001c1c0401df401df601df2e071fa12df0f9fb9adff3f02d41ef00e0f3e0fb7b0001ff0daf00401df0b00001ff1cf9f1c01c070fbce0f70f00ac0a0a0e0f001c0547fbc70f24f011dfe0fe0f0a0d8f01c1c0011df011df601df1e033f912df0f9f70f3e0fb47f0daf0e0011df0010001ff0ea60abcabe1f650dfaa0a49f650dfa0d03f52f1b41ef57fa1a0430001ff0ea11e0ccbc0abebf811df1e0aa1fd2f2b0001ff33f050040001ffa00405941ef5941ef04660601bbd060acac01b09bfb01b0e0609b71f97f1b550001ffbdac0c4f00660bdbdfe0001ff2e0e2f900001ff0f9f01b0e7f0e0ac3e0fbea0001ff09cf00bd0522df1e0a0a0e08da5f00ab0e0c8f740001ffa0f2f0042e040b9adf02cf00bca1fd2f00ab0e045f29febff2f0041e041e0aa1fd2fab0e045f740001ffa4f0001ff0090f0e0120001ff2e0ccbc0ab45f711df1e034f000dc8f0711df033fe10001ff3e0a5f520001ffcc3b0001ff00ab3e010110e02bcbcfb24fc52df60abbcbc0a021bc11bc06 54))) (by decide +kernel)
def ZfH : List Zj := Zm Ze 256 9 [0x4081c340c1031,0x450082c1c140c1031,0x420082c1c140c1031,0x4202c1c140c1031,0x450081c140c1031,0x420081c140c1031,0x534081c140c1031,0x474081c140c1031,0x4201c140c1031,0x4082c1ca40c1031,0x4081ca40c1031,0x4081c14a80c10c9,0x4081c140c10c9,0x40814ec0c1221,0x4081c140c1079d5]
set_option maxHeartbeats 0 in
lemma Znq : Zd Zg ZfH := capStep Zz (Zl 284 887 0 (Zb Zh 441 (unW 0x554c75f110af55f55f0e1cb41ef60117c00e40112525d7fcda0fd7f1ab41ef1e19b41ef1128b41ef848481887e185e188104f013f013f4050cd9b0cd009b04040ec00909499b49090e020f0142e014088f50f0e0cc013f5e04c0021f90e0404acac0acf0acfbcfb45f78f00eacbc0601df0350001ff0a0a0e0ac059c0001ffbcacfad0001ff601df078fa0911df0acbc000f601df0e07ce12df0f9facf050f00acbc0e0f2e0fb9c0001ff01b0001ff84f0e0601df032df60d2d0eabfdab1bcc92f0d57f92fabab1b8d50dddababc9f92f0dddabfdab18fab0d92f0dd1f21f8d5532dfababc8fc9f92f8d0001ffb5f0d1810001ff60aab7f0dfaae0fa0aabc7f0dfaaa40001ff6c0001ff19fa10001ffaa4aa40e0a0ab0e0e0f4e0a06c0001ff240001ff0e04004601babab5dd0eabcc23fe0f4c0c9f571f92f750001ffa01b0001ffdd2df0fab7b0001ff58d432df1b103f1601bab0dab6ab5cc72f2d23fe0f4c071f03fa000dbcf0f72f6bfd01df01e22dffaf1b72f0c2df0e22df6fdabab93f4c8dc9f4cd1f92f29f1b0001fffd0d2de1fab4bff0f52d332dfabfb2dfd22df33f09b1bf6bfc00001ffab33f01bf0f40001fffaf6f9f60601bbce0fbce0f0e0f1b0060a0a0e06059cfbc1b45fbde0f0a035f0660bdbd601df2e0f2fb12df 60))) (by decide +kernel)
def ZfI : List Zj := Zm Ze 256 9 [0x4081c140c107af1,0x408140c101879,0x4081c1424106479,0x4081c380c106479,0x4081c340c106479,0x4081c140c581079,0x4081c140c241079,0x4081c14241079,0x4081c380c1079,0x4081c340c1079,0x4082c1c140c1079,0x4b4081c140c1079,0x420081c140c1079,0x4082c1c140c1119,0x4081c140c1119]
set_option maxHeartbeats 0 in
lemma Znr : Zd Zg ZfI := capStep Zz (Zl 284 887 0 (Zb Zh 430 (unW 0x201e1050bc9b0110fb04011009e15b41ef8e10c41ef1fa41eff9fb01df193f0e050f2e0fb2c41ef2c41ef8d19b0e0c01dffaf0c41ef6051e14c914f904cdd90fb41ef18d110afbaf91e14d41ef6001157c14f9b04c54075f1e10af1e14d41ef98ffa41ef61b193f0e014f00c2f1e085f75f633ffb41effb41ef9120f00102e0df6cb41ef660601b6b14f14f014f1b009b6d4f08c08c0e085f75f66033f6b6b4c6bbb41ef14f08c09b00e8f01e0df6b1e06cb41ef6b1c01c062f8b014f062f00ac0a0a014f0075f1c0e1f8b8b2d8b14f0a00af00c7f00e0df8b14f1e01ccb41ef8b65088f601b2010f6ac015fac01b0501b0e075f60f0f22c4f215f075fd1f00af00d4f0dd0df21e06cb41ef6088fc7f1e04040e0e2f0410075f44075f75f910af400106cb41ef0e04a1f00410075f44910af4010104cb41ef600d4f0085f75f6b6bbb41ef4c06b3e06b66b1e075f8bfd08b3e08b01c8b0088f20f0e075f275fdd023e0266025257c7c57c210f2e4db41ef112dce10af5e1cb41ef1e10af010af0affd2df0e03d41ef0af00af75f75f0af0e1cb41ef1cb41ef20f70df1011e075f175f 53))) (by decide +kernel)
def ZfJ : List Zj := Zm Ze 256 9 [0x408140c10183da5,0x408140c10183e61,0x408140c10bc3d,0x408140c10843d,0x408140c109c3d,0x408140c5810183d,0x408140c2410183d,0x408142410183d,0x408380c10183d,0x408340c10183d,0x4082c140c10183d,0x46c08140c10183d,0x42008140c10183d,0xc40408140c10183d,0x1800408140c10183d]
set_option maxHeartbeats 0 in
lemma Zns : Zd Zg ZfJ := capStep Zz (Zl 284 887 0 (Zb Zh 467 (unW 0x9e1f94b94b2db92af98285fad41ef9d41ef93fcdf9117c1e12e1f24b24be7f2db2c6f28d3f213c1f2f1e1a7f3e192d9bcc94b94bfde8f989119190e1b0f11a80df919c2cc9b9b6d4b9b4b94ffdd4f4894f0e9c3c9c2e1f60df1e19c8d41ef7d41ef93fcc56d4bdd4b6af48544f46fcca5f91ccf67f060001ff49f19b123ffd3bff2df1fb3df129fab2e1f0e4b2eafcb8ccb4b4b26b44f84f6b4b4b8c6b246f6bd8f8d6b0e4b8cfd6b3b6b26b6af0e4b6b8c5d5ddba0f0e4b41f9b541f6af0e4bdb8b03f57f8b0e4b41f8bdbbaf8b35f8d8b0e4b41f9b8bdb8b8d8baaf0e4b8b41f86f86f25254dc90df20f4d08f8c90df82236f08f2c90df239fdd82d4f271fe2f2c90dfc90df290f883b0e2cf2df24dee0001ff2869f2cb5af74adf26d41ef484850f86d810f48b5f89844cd40e840e83b2818184cbaaf891f45d41ef286d820f41bf898494f4cd4840e8494f818184252500f00f500f210f2e4118d6e16d0e18ce12525c5fe60df5c5f210f2e411dd6e16d0e188e1f941ef11252587f0b50f87f0e841e8112d2e183cd3f3e86d6d0e84e10e8f941ef3c8e7f2fbd3f2121f1e100f2e1210f24b2813c15594f510f94f2d2e100f113c41ef3c41ef1f70df11220f6d4b0e489c9c003df3c9c 58))) (by decide +kernel)
def ZfK : List Zj := Zm Ze 256 9 [0xf00408140c10183d,0x42008140c183d,0x408140c101901,0x408140c101911,0x408380c1018be,0x408340c1018be,0x4082c140c1018be,0x42008140c18be,0xc40408140c10be,0x408380c101882,0x408340c101882,0x4082c140c101882,0x42008140c1882,0x420081c340c1082,0x4202c1c140c1082]
set_option maxHeartbeats 0 in
lemma Znt : Zd Zg ZfK := capStep Zz (Zl 284 887 0 (Zb Zh 322 (unW 0x152df1d5c1bdfd3f6b7b2c1d053dfc2bdfd3fd21df15053df99d81f52f393d2f12b17d1b0f19c1052df520df4010001ff952fd3f1f0001ff12f826b520df28cd2f910001ff52f42f6b520df6bd3f2d3f6b7b3df6b520df4b5d6b71f8b520dfad3520df9d520df52fad38bd0fad3ad520df4b86f86f2af2821df220eddf25cf22d3f24d2f3c1f43df1d3f11a7fb50df1721dfb30001ff1550f9d9d81f9d9dd2ff43df07f81f1d3f2bd3f17d1b0fb0f11f42dfa30001ff87f4fb0be00001ff07fd3f34f8c3df823f2a30001ff6b87f28cd2f610001ff6b287f07f42f6bd3f2d3f6b08f6bec3df87f6b4b621df503df8b87fad0b41f9d0b8b5cf07fad8bd3fd0fd3fad3addc3df87fad4b2525c5fe60df5c5f210f2e4118d3e17c41ef1117f6c41ef0e10e5df11d5f9e14c41ef1252500f00f500f210f2e411fd05fe1180df2e1950fcc59bb0f56c956cb0f4c6c49b5954ebfb0f6cc8f2d19c8d1b0fb0f14803df1c14df19ba80df5a80df51160001ff16c148d41ef7d41ef24b24b2db2eaf28291043df212122db210e2 50))) (by decide +kernel)
def ZfL : List Zj := Zm Ze 256 9 [0x4081c14a81082,0x4081c38881082,0x4081c34881082,0x4082c1c14881082,0x474081c381082,0x474081c341082,0x474082c1c141082,0x48c081c141082,0x450081c140c82,0x4082c140c10191e,0x4081424101886,0x408380c101886,0x408340c101886,0x4082c140c101886,0x42008140c1886]
set_option maxHeartbeats 0 in
lemma Znu : Zd Zg ZfL := capStep Zz (Zl 284 887 0 (Zb Zh 267 (unW 0x531df0cf1ccf12e528fc2f98edf463dfc98df7d10e5dfd5f2b1b0f141852df0cfb9f98fc5ffbed17f7af3b3b120cf6bb9f6bc5f250f217f263df6bc5fd5f26bc5f4b8c6b431df0cf8b5bf8bc5f50f79f41f52d0001ff8bc5f8cf17f38bc5fd5fd0f8b6d4b41fad20cf2c60001ff22fb30fb53df90f217f0b20e5df90f22cd290f8752dfe30001ffd4f0efb953df0a3fa3f91e052f303a1fd2f1e0131df0110001ff0370a1fe7f0d2f0d2f00903a3fa3f44e0352dfe6fdfd2f91fb8f52fa3f3750a1f91fd2f8cd2f74fb8fb8fa3fa3f2ca3fa3f8cd3f0e5cb8ff21df091fa1f91fb8fa3fa3f3a3f91fa3f30bbdfeb91f391febb8f252dfa8f03c1bdf352f52f72a8fa8f353df02c2ca1f6bd2f2c52fc2bdf52fc2bdf52f52f6b2c52fd3f0e6ba8fe21dfa8f03a1f0e352fc2bdf52fc2bdf52f52f303cdf52feb3eba8f0e088f353df0e03a1fd2f85f03a3fa3f97d5df7074e0 43))) (by decide +kernel)
def ZfM : List Zj := Zm Ze 256 9 [0x46c08140c1086,0xc40408140c1086,0x408142410189e,0x408380c10189e,0x408340c10189e,0x4082c140c10189e,0x42008140c189e,0x4082c140c10d41a,0x408142410541a,0x408380c10541a,0x408340c10541a,0x4082c140c10541a,0x42008140c541a,0x408142410641a,0x408380c10641a]
set_option maxHeartbeats 0 in
lemma Znv : Zd Zg ZfM := capStep Zz (Zl 284 887 0 (Zb Zh 269 (unW 0xdb1e2df8b8b0edb85fd0f3873dfdb38bdb4b41fad8b86f8b20e2df22550f2dbdb85f225bbf0b2cd2683df80e2d31df122f55322f173df37c0b98edf22f313131122f9c1c52df98f580df50e3126b30f580df222f273df6b26b580df4b8c6b6b580df5d6bc31df8b580df0b79f580df173df1e38b34b3ad338b0e20b30f22f0b20b220b20b80e2b52df600001fffbfb073dfa31dfd9f1a50001ff11e5763dfcdcdf2b17d1b0f141952dfd9fc6f98fdb20ffbfbcdcdfb20001ff2c3df66f12d9f6bc6f6b2db20f28c6b030001ffcdcdf26bdbd5fab3df6b6d4b8c6bdbd9f8ba50001ff8bdbdb41f9d0001ffdbcdcdfd0f8bd5f38bdb4b41fad2d9f28af25ed2dbdb80adf763df90fcdcdf2290f0b2cd290f8760001ff2631df27c41ef7c41ef30e5df20eddf28cfd5f2e5ddf2119b1b50df1dc41ef6c41ef6c41ef38001ef17f263df0e5df30e9df17f317f0bd5fe59df17f7d1c98df7d17f1 43))) (by decide +kernel)
def ZfN : List Zj := Zm Ze 256 9 [0x408340c10641a,0x4082c140c10641a,0x42008140c641a,0x4082c140d04101a,0x408380c58101a,0x408340c58101a,0x4082c140c58101a,0x40814dc58101a,0x408148858101a,0x474081458101a,0x408380c24101a,0x408340c24101a,0x4082c140c24101a,0x40815a824101a,0x40814dc24101a]
set_option maxHeartbeats 0 in
lemma Znw : Zd Zg ZfN := capStep Zz (Zl 284 887 0 (Zb Zh 295 (unW 0xcb4cbb20001ff290f490f44d8cdad3df1e807f07f066df07f07f8cb1d2df90f90fcbb20001ff290f0b90fcd4d8990df9d3df3e890f90f990df0e8341df162df4dededf48c60001ff48060001ff0b8f3df241df3bcb4dededf23bd9f42f4d42f760001ff42f6d4b8cfc0001ff110001ff27f3df42f2c6b8c4dcb2cb6bdb513df4d74adfd0fad0bad4dad3ad4d4b9d0b0bad1f0001ffad3adb9fadc93dfad141df4574f91f083dfd2f3d2f999df91f391f8cd378edf7de9f91f8830901ef91f8041df45353d2f8630df3352f8894f8cb4cb920001ff90f91f394fd2f8cd4d3df0e807f94f07f066df07f07f8062df790df91f43b3b8c6f0b5f0001ffcbcb790df42f91fe20001ff42fd2f3b242f42f790df4bbcfb00001ff4f3df42f2c6b94f790dfcbcb6bf31df413df790dfad91f3ad790dfd0fad6d4bc6f9d0b0b36f0001ffad3ad0b560001ff893dfadf52dffbc20001ffc6f0b2f3dfe31df4e2df1195595773df7d22f11b0f14119c1d52df3e2df98fdb20f85f730001ff93c3df9122e2df6b6b2db20f28c85f26bd30001ffdbcb3df6b6d4b8c6b6bdb5d6b 52))) (by decide +kernel)
def ZfO : List Zj := Zm Ze 256 9 [0x408145c24101a,0x408148824101a,0x4083824101a,0x4083424101a,0x4082c1424101a,0x46c081424101a,0x420081424101a,0x47c081424101a,0x474081424101a,0x4081618101a,0x4081624101a,0x4081554101a,0x408161c0c101a,0x40816680c101a,0x408158c0c101a]
set_option maxHeartbeats 0 in
lemma Znx : Zd Zg ZfO := capStep Zz (Zl 284 887 0 (Zb Zh 390 (unW 0xcb3d2df90f455cbcdc20001ff390f6d4b490f90f41890f880adfde3df890f8124812cb4d2df90f4cbc20001ff290f9c46d4b0e8ce3df0e83ce69df427adf8cb5d2df90f4cbc20001ff290f6d4b90f418be3df890f8140e5df813bf13df33b23b3b3db3d4e832ae3df0e320e82232db2883b533b23b3b3db3d4e83990e390e82232db2883bd13df23b23b3b0bdb3dd3f4e8229e3df0b20b20e8220b2db288b41df4221fc83df44d44d0b8cd429d88428a41df700001ff28dcc320001ff0b4d0b4d30f0b74f88b90df8e3df9d0b29d30f880b230f8941df800001ff2fb8d0bcc57f0b4d0b4d0b0b82b773df22f0b20b0c0b81f841dfa00001ff2fbcc0bcc27f0b4d0b4d94f0b0b894f76f9d0b29d20b17f0b2741df3b5262dfa00001ff23be7f3bdbcd4ddb4db4f0a0001ff8110001ff55d0001ff720001ff2dcc0b28f0001ff7bf20f293df2641df3bd00001ff23b0e4d35f42f4d42f2310001ff27afd20001ff24d21cfb5f22c50001ff22f0001ff24d4d2cb2db713dfd0fdbd0f4d4d0bad4d4dadd0fdb4c0b0b4d0b4dcd3df0badd0fdb0b29f4d4d483dfad541df49b0b2683df40b44d8630df0b0b52f0e8441dff00001ff50b271f0e0b4d8a90df0b673df0e0b3d1e8 57))) (by decide +kernel)
def ZfP : List Zj := Zm Ze 256 9 [0x40815a80c101a,0x40838dc0c101a,0x40834dc0c101a,0x4082c14dc0c101a,0x40815200c101a,0x40814a80c101a,0x40838880c101a,0x40834880c101a,0x4082c14880c101a,0x4082c480c101a,0x4082c380c101a,0x46c08380c101a,0x42008380c101a,0x47408380c101a,0x46c09880c101a]
set_option maxHeartbeats 0 in
lemma Zny : Zd Zg ZfP := capStep Zz (Zl 284 887 0 (Zb Zh 323 (unW 0x451df423df350b3df1af94f30b30b94f1af6c7d337d3317f38b351df41f3ca3df79f890df0b91f3ad41f337d79f0e38b79f0b251df323df34c0b0001ff6c0b3ad0b6c3dd173df0e36c39d8b151df223df39b96f1af0b3ad0b1af6c7d337d3317f38bdb5962df123dfd0f3c0fc0f6d4bc0f4bdb79f41fadc0f51cf720001ffcc1cf38bc0f50faa3df8bdb5762df520001ffd0fdbdb3a0df000001ffc0f51cf820001ff4cbcf8b0001ffb40001ffc0fedfc0001ff653dfc0f662dfa30df2d3d93df80d352f051df8ca30df2cfb4c2c2c84f2c4b21ff73df8c0e2c52f42f6ba30df6bf41df41fa30df3f93df0e34b0b3a30df0e352fad38be41df56c2df49bfb9b830df9b335f6d4b4fd34f418683df885f939898194412d41df452cf33d93df34b0b31822f338381331562df760dfa20001ff490f87af12fd5f07fcb8c760df2a20001ffcb8c8ccb8c4bcbcb8c0f3df2c5d6bd5fd5f760df07f42f6bc41df41f760dfd0f9b344f41f4bfde00001ff41ffe3df760df386f8bd5fd5f27adf07fad8bcb2d2df90f4cbe20001ff14390f6d4bd3f8841e8ee3df0e83c844990df0e8 52))) (by decide +kernel)
def ZfQ : List Zj := Zm Ze 256 9 [0x4082c340c101a,0x46c08340c101a,0x42008340c101a,0x47408340c101a,0x4e4082c140c101a,0x46c082c140c101a,0x450082c140c101a,0x420082c140c101a,0x534082c140c101a,0x474082c140c101a,0xf0082c140c101a,0x46c2c140c101a,0x4202c140c101a,0x4094c140c101a,0x40a64140c101a]
set_option maxHeartbeats 0 in
lemma Znz : Zd Zg ZfQ := capStep Zz (Zl 284 887 0 (Zb Zh 241 (unW 0x3bb23df31ab3b334b34b3b3893393313313b5d42dfa23df21ab93f3bdb6d4bdb4b3b485cc0001ff0bf9cc0001ff315c3df72f10e5df951dffde62df923df293ff2f0d84f03f2bf0f0d22f97f10d0c0d153df851dffdd62df823df293fcce1f94f84f000001ff94f0eabd04df11f9f7d41ef93f37b9df3db3e6fdf7d98f398f472dfe6fdfc0f79f890df91f8014df3372dfc0f3a0dfc73dff04df12f272dfc0f47f6c373df31172dfabc0f6b0001ff0d073df072dfc0f96f1afabab317f910001ff99fabc0f910001ff72fc04df72f953df751df8c21b0001ff8c4b8c4b30f890dfd1f91f083df42f8c2c6bb04df8c8c6b890df8c651df723df2c8dba0001ff2c4b2c4b6cf2f2c42f2cdd22fb5f6b2c6c2c053df6c551df623df2ccba0001ff1af4b1af4b94f1af77f8c42f94f2e5d6b17f263df6b1af3b5b62df523df23bc0fc0f6d4bc0f4b3b8c42f52d0001ffb20001ffcc2d0001ff2c6b20fb3f6bc0f 44))) (by decide +kernel)
def ZfR : List Zj := Zm Ze 256 9 [0x4092c140c101a,0x5cc08140c101a,0x4d808140c101a,0x46cf408140c101a,0x4f408140c101a,0x4e408140c101a,0x5d008140c101a,0xc4046c08140c101a,0x44c08140c101a,0x4b408140c101a,0xc4042008140c101a,0x48c08140c101a,0x47c08140c101a,0x2f80408140c1019,0x42008140c581a]
set_option maxHeartbeats 0 in
lemma ZnA : Zd Zg ZfR := capStep Zz (Zl 284 887 0 (Zb Zh 359 (unW 0xd61df033df559d50f9db80df81f7d78edf7d81fd2f2b81fb0f81f94f08f050001ff1e123b0e123b3b00fdb3d0e123b3b1e41e1c14dfce100f2e1661dff23df348deb3df34b34b30f3861f0e874f88b90df97d317d30f83130f8fb561df55e1df438abe7fa0f6d4bdd4b35f432f4803f8183df4499b31b14df0e414c30001ff361df372f2d6c3df6c3d0b39c122fcdcdf261df139ddcb3df34b34b30b3839c7d9c17d19c1161df50f1dfe23df31ab93f21f6d4bdd4be4ffb940001ff0b4885f9399319bc3df72f1f30001fff51df372f2d5c3df1af3d0b2bce01ef8001efe51df1366ffdab3df34b34b94f30b3894f9c7d9c17d19c11d51df5902dfd23df166f9c3b93fa0f6d4b2d4be4f293df48972f33c814dfa0ff6f260dfe43dfc51df9bb02dfc23df31ab93fa0f6d4b2d4b36ffb193df0b4839fbf3166fac3df72f1c02df3ab1b3df1af0b66f317fb51df13fda0f7b3df34b34ba8edf3861f889c7d9c61f7d189c61fa8edfa51df13dda0f6b3df34b34b2901ef3861f889c7d9c61f7d19c61f13b5742df428ab3b2cfdb6d4bdb4b3b4485549414df31441 52))) (by decide +kernel)
def ZfS : List Zj := Zm Ze 256 9 [0x42008140d241a,0x42008140c241a,0x408145c241a,0x4200814241a,0x4200814dc0c1a,0x40814cc0c1a,0x408145c0c1a,0x42008380c1a,0x42008980c1a,0x42008340c1a,0x450082c140c1a,0x420082c140c1a,0x4202c140c1a,0x4204c08140c1a,0x45008140c1a]
set_option maxHeartbeats 0 in
lemma ZnB : Zd Zg ZfS := capStep Zz (Zl 284 887 0 (Zb Zh 421 (unW 0xe71dfe33df39372f9c332b21fd6f3993d8fd6f2bbf0001ff0b3930b12f0b2bf0f3163df1a0dfd6f12f0ba00001ff52f1dfd33df85f97d7d32f7dab2dab93fdd9b0f6c9b6c67ffbd40001ff9d481ffba14df1b71df4cb72dfc33df2b8d93f2b4c0c0da0f0ca2f35f0c2bd1f9b0d740001fffb0001ff5e0001ffa2f0c2bb63dfc04df753dfa2f0c1f3dfd43dfa71df4ca72dfb33df2b7d93f4c2da2f5cc0cb0f6c35f6c350001ff9cf3f0001ff481fab063df814df1971df4c972dfa33df2b3ab0dab93f4c8d51a0df4c35fd6f550001ff12f0bd04df72f853df871df933df2c52b524f2c2e6c2ba0f9b2ca40001ffdcf8e0001ff6c6c2bf0f5df53df0e6c0f3dfc43df771df833df3fcdf7d97d549f0e6c7d6c6c12fabf9d555df7d97d9d6c12f9d0cf0f7de53df6c6c12f9d671df733df7d57d5f90001ff0e6c0ce2f9d7d9d7d9e0001ff9d6c6c9d0cf0f7d5c53df6c6cfe3df9d571df633df353d53d36f3df3d3990e393e8a90df2e83d434a90df40e8471df533df35cb5690df33f3df690df399c0e396e8cb434290df488371df45512f9b2b9b7d12f7df2fb0f6c8d12f4d3df4d5f07f81f1171df433df2bfb9b2b59b2b50c9d50c9dc2f0c8e3df9d81f9d81ff80df81f2bd1f9d200001fff80df0c9d3df81f071df333df0b53d53d0b53d0bc7f8e3df0e0b3d0e8a90df883d90f0b90fa90df3d0e8f61df233df9d550f9d9d74adf2b81f9d81f9d81ff80df81f97d81f81f7d81fb0f81fc60001ff81fee3df1e61df133df55d3df99d81f52f7d97dd2f2b81f7d81fb0f81f12f12f1 72))) (by decide +kernel)
def ZfT : List Zj := Zm Ze 256 9 [0x4742008140c1a,0xc4042008140c1a,0x228042008140c1a,0xf0042008140c1a,0x4081c142410d6,0x4081c480c10d6,0x4081c380c10d6,0x4081c340c10d6,0x4202c1c140c10d6,0x450081c140c10d6,0x450081c140cd6,0x4081c340c241056,0x4081c38241056,0x4081c34241056,0x4082c1c14241056]
set_option maxHeartbeats 0 in
lemma ZnC : Zd Zg ZfT := capStep Zz (Zl 284 887 0 (Zb Zh 232 (unW 0x781df182df98fcaf1d0b660681df2230fcafcaf30f21d5216f229f6022caf0e44df059fcaf0bcaf1dbb0b16f0e0b60f00bda0df5b00beb581dfededf30f1d0bfa02d0001ff002c41ef2c41ef22ffcf22ff14dffcf4e0a00001ff11022f073df700001ff9f2dfe14df22fabf050230f0e06b6b5d0fc7b0e050e079f08b8bf4f0fc7b0eb06f2df0bc0e0e14df9f0001ff070f007b0e00bf0e030f22021e072b043df0e7d2b7d7d6c7d6c2b0e7d450001ff7d81f2b7d12b47d12f7d52b514df2bb0f6c2b6c2b12f0c74adf2b81f2b1d3f020001ff2b081df2bf33df7d58d7d52b45f2bb0f6c2b6ce7f2b0c0c2b9e3df2b81fd3f2bcdcdf2b1f6fd50dff43dff71df47df0f7d7d2db04df7d6c7d6c7d98edf7d9d7d78edf7d81f47d198edf9d 36))) (by decide +kernel)
def ZfU : List Zj := Zm Ze 256 9 [0x4201c14241056,0x4081c17981056,0x4081c16241056,0x4081c15541056,0x4201c380c1056,0x420081c340c1056,0x4201c340c1056,0x4202c1c140c1056,0x44c081c140c1056,0x4081c145c2456,0x420081c142456,0x4081c14cc0c56,0x4081c145c0c56,0x420081c380c56,0x420081c980c56]
set_option maxHeartbeats 0 in
lemma ZnD : Zd Zg ZfU := capStep Zz (Zl 284 887 0 (Zb Zh 228 (unW 0x3fcdf22f1d16f31d22fbc0abdf1d31dbb555dfe1bdf1dbcbca3f31d16f31d8bbcbbe1bdf1dbcbca3fa81df531d330f16f30b3243043773ec41efbc2cf31d1e1bdf16f30be1bdf47bb22f1d16fbb1d22f524dfbb0abdf1dbb1dbb98edf1daa0df981df424df0b1dbb30f16f0b30f0b215f090f5b7724f1df98f1bc0b85f31d331282df8a0df22f1d5316b30f2c8a0df222f1d1d22f22f6b22f1de1bdf1d6b6bbc8a0df273df881df38a0df0b79f8a0df31d1d173df8b331de1bdf1d8b8b38b222cf3230f1d3316f0e30323037223230f1d3316f0e30323037223230f1d3316f0e303230370b220b30f22f1d1d22f22f20abdf1d98edf1d2 31))) (by decide +kernel)
def ZfV : List Zj := Zm Ze 256 9 [0x420081c340c56,0x4200840140c56,0x4204c081c140c56,0x450081c140c56,0x4081c1424139e,0x4081c1424113a,0x4081c380c113a,0x4081c340c113a,0x4082c1c140c113a,0x420081c140d3a,0x81c340c241066,0x4081c145c241066,0x81c34241066,0x82c1c14241066,0x4b4081c14241066]
set_option maxHeartbeats 0 in
lemma ZnE : Zd Zg ZfV := capStep Zz (Zl 284 887 0 (Zb Zh 246 (unW 0xae2df00e24df085f009e2df088f0ac1e0134dffcf00b573df0bb08c0df0e0e7f04c5e2df1b2acac0ac1b0501b0e0f24df22473df2acac0ddfb0c6f02ed0df05b00054df007e2dfd24df620b673df076e2df0e08c08c0e08dd1fdf08c08c0e1fdf02c00ededf0e005f001d16f122fc24df30abdf3bb31d1d11d1a3f482df98f0f0df1d3d3f031230f0f0df0f0df2c24df16f6b8c60a6f6b5d6b0f0df7b8c7b4c0f0df0bf1f316f1e30a6f338b37b37b220bbb16f20b6070e25b00b7220bbb16f20b6070e25b00b7b81df0e22f116f3bc330b0bc3085f22f22f1dbc1dbb22f1d1d22f32f30abdf1d31dbbe1bdf1d1a3f22f1d16f9b1d22fbc22f1dbc1dbc524dfe1bdf1dbcbca3f 33))) (by decide +kernel)
def ZfW : List Zj := Zm Ze 256 9 [0x420081c14241066,0x47c081c14241066,0x4b4081c380c1066,0x420081c380c1066,0x4b4081e5c0c1066,0x4b4081c340c1066,0x420081c340c1066,0x4202c1c140c1066,0x47c081c140c1066,0x4081c145c2466,0x4081c145c0c66,0x450081c140c66,0x420081c140efe,0x4081c480d0412,0x4202c1c140d0412]
set_option maxHeartbeats 0 in
lemma ZnF : Zd Zg ZfW := capStep Zz (Zl 284 887 0 (Zb Zh 151 (unW 0x882df9e0001ffe9f710001ff0e0aa1f070f007b934dfb73df0acb0001ff031d111b33bb1d11d1a3f0fb41effb41ef85f1fcffcfd1fdf9fcf0e0fcf0fcf2e075f75fe1fdf88fe1fdf0e1fdf085f198adf998adf5e0770075f75f088f50e085f00b334df3e07703f2df00234df0074f85f3130f7310001ff2f2df98f134df0da73df11f2df66b0f24dfca21ef1d973df6b0f2df60e24df85f0585f0ee2df8bfcf1d873df8b585f0ce2df00034df074f85fbb030f7be2df09b2f24df0fcf1d773df2 25))) (by decide +kernel)
def ZfX : List Zj := Zm Ze 256 9 [0x534081c150412,0x4201c380c5812,0x420081c340c5812,0x40840140c5812,0x40b00140c5812,0x4202c1c140c5812,0x4081c14a85812,0x4081c38885812,0x4081c34885812,0x4082c1c14885812,0x474081c385812,0x474081c345812,0x48c081c145812,0x4081c140ce811,0x4081c980d2412]
set_option maxHeartbeats 0 in
lemma ZnG : Zd Zg ZfX := capStep Zz (Zl 284 887 0 (Zb Zh 275 (unW 0xeb03a1f0e0a6f012f007b9337bcb0cb089fcb0505b20f05b00e7e2f77a1f2e70cb051c7fcb00577cb019f024df89f283dfcb5b0344df7701cb030001ff07e1df074f374f74f70a1fb9adfe7f0d2f0d2f2cf5e03e9f183df0691df074f91fa1fd9adf91fd2f05fd2f74f91fbc91fbc0e5cbc05fe9f91f083df5c591df0391fa1fd9adf91fbcebebf1f3391f33a82df140df091f37491df140df140dfb34df005f05fa1f05fd2f5c5c6b140dff73df140df6b391df140df091f33a1f33ebebe30df0e30e088fb34df0e03a1fd2f3e03e73df70982df6b0df91fe9fe6fdf451dcb4cb0b0b91f34a1fd2f60b4100f60f8331cb94fcbbbbb91f344d2f2bb9c100fbb8331cb06b0df05fe9f1b1d2d3dfa3f291dfbb6b0dfbb91f3bba1f6b0dfbb8b4b0df5d0001ff7b0df0b30e1d8b0074f74adf7a1f74adf0d2f0d2f0e00be9fc73df0 41))) (by decide +kernel)
def ZfY : List Zj := Zm Ze 256 9 [0x420081c340d2412,0x40840140d2412,0x4202c1c140d2412,0x420081c340c2412,0x40840140c2412,0x4202c1c140c2412,0x4c081c140c2412,0x408145cc02412,0x40814c02412,0x40814ec2412,0x4081c15902412,0x4081c15202412,0x4081c156c2412,0x4081c145ca82412,0x4081c14a82412]
set_option maxHeartbeats 0 in
lemma ZnH : Zd Zg ZfY := capStep Zz (Zl 284 887 0 (Zb Zh 237 (unW 0x9c2df0088f054df0e0bb0c3f3e00b683df7008c2dfa0f0bae0001ffbd3df00f91dfe44df0b6070b0b25b00b215f0b722e91dfd44df2cf0b600b25b00b0b70b0b72d91dfc44df0b600b25b00b0b70b0b72c91df8b41ef2a25a0ba44dfa220b2cd23e8220b20b22e8b91dfad2df252525f0b744df25f220b215f23e8220b20b22e8a91df9d2df50b244f0e0b25f815f8334df0b0b3e80e074adf0e0bb0a0e09003d1fdf93f0b0b03991dfd82dfededf0d8d3df1dcbcbbb74adf244bb424bb3bb4100fbb84231891df0cb0ededfa02c01d7d3dfa3fc82df91fd3f51dcbcbbbbb34d2f2bb149c112fbb8331cb02cd3f1d5d3dfa3f 31))) (by decide +kernel)
def ZfZ : List Zj := Zm Ze 256 9 [0x4081c385c2412,0x4081c345c2412,0x4082c1c145c2412,0x4081c38882412,0x4081c34882412,0x420081c382412,0x47c081c382412,0x474081c382412,0x420081c982412,0x47c081f042412,0x420081c342412,0x47c081c342412,0x474081c342412,0x4200840142412,0x40840142412]
set_option maxHeartbeats 0 in
lemma ZnI : Zd Zg ZfZ := capStep Zz (Zl 284 887 0 (Zb Zh 332 (unW 0x7a1df28d22bb22dd54fbb154df54f15f2bbbb90f215fbb22bb22820b20b26a1df2fb9bbbfd9bbb554dfbb54f0ebb1dbb276f76f0b5a1dfa608ca291fa1ca030faa5c5ca8ca2c83df5c4a1df01f600df0df4cf230f80f1c80f030f80f80f74f5c05c80f550001ffb54df230fb83df5c3a1df1b6fb09b1b1b4cf510f206f1c06f006f1bc8f0a0f1d4c0001ff27af1ba83df06f80f60f00bb101df30f80f30feb74f0eeb80fbb0b30f0bebdc60f50bbdcbb5f0001ffbb6c0df06fbbbb006f1dbb0be00001ff6c0df0ba60f091fbb2f0df91fa91feb91febabb0b91f0beb80f60f00bb001df001df80f1eeb80fbb0e0bebdc60f50bbdcbb2f0001ffbb2c0df2c0df06fbbebbb06f1dbb0bfd3df2c0df0b2a1dfa8caa64c0aa9bab44df2aa05c6ba8c883dfa6baa60f0bb0b0ba44df540df0b0b0ebeba0beb1a1dfe82df73f067f0b0be0001ff700ed3df00a1df04fff0df73f73f6502af33fcc4cf9b244f73f05c5c73fdd021f7c0001ff1cfcb783df73f5c05c73f73f60f0bb0b0bbe0001ffaf0df0b0b0ebeb73f00bcd3dfaf0df0b0b0eeb 51))) (by decide +kernel)
def Zga : List Zj := Zm Ze 256 9 [0x450082c1c142412,0x420082c1c142412,0x47c082c1c142412,0x4202c1c142412,0x47c2c1c142412,0x4c081c142412,0x204c081c142412,0x4204c081c142412,0x44c081c142412,0x450081c142412,0x4b4081c142412,0x47c8c081c142412,0x48c081c142412,0x4fc081c142412,0x420081c155412]
set_option maxHeartbeats 0 in
lemma ZnJ : Zd Zg Zga := capStep Zz (Zl 284 887 0 (Zb Zh 289 (unW 0x1b35031b3cf0001ff321b31c30353f371d33ae3df1b3a3f1b1df6ec0bb9bbbddbb23f0001ff5b1cbb0bb53f53f1c0df1dbb30f8e3df0c0df0b53f640001ff09e1df0bb700c3f0e7f001c4e00b0593df0840001ff8e1dfbb0080f74f1b68c0df0bb0bbbb21b5b1cbb0bbbb753f620b1b68c0df00b53f680adf0b6f0001ff0b280adf1b5b1c0b00b0b7fcf00b0b7e3df1b0b0b00bf08f1df0bb0bb01b0c3f00954df0e01c1e070b00b0493df730001ff7f1dfbb9b1bdd4f0001ff006f1d6e3df6f1df4cbba0fbb8c0dfbb9bbb0fe0001ffbbbb0bb1dbb0b5e3df8c0df0b5f1dfbb01b0bb8c0df050bb254df01b0ec00bb01b0e00b0bb0b0b393df8c0df0b00b0ca1df0492df00bb030fe7f0030f074f070e0464df30ff83df0ba1df1bccf82df6cc1b20fe7f1bdcdc3b0001fffbf21cf1be83dfaa1df292df6bb0080f079a1df192df0bf0001ff0dc06f1d3e3df8a1df092df01baf0001ff0dc002e3df 44))) (by decide +kernel)
def Zgb : List Zj := Zm Ze 256 9 [0x460081c14700c11,0x40815640c12,0x40814c00c12,0x40838ec0c12,0x40834ec0c12,0x4082c14ec0c12,0xf0040814ec0c12,0x4081c16f40c12,0x4081c15900c12,0x4081c39200c12,0x4081c35200c12,0x4081c17a00c12,0x4082c1c15980c12,0x4081c17a40c12,0x4081c38cc0c12]
set_option maxHeartbeats 0 in
lemma ZnK : Zd Zg Zgb := capStep Zz (Zl 284 887 0 (Zb Zh 304 (unW 0x9b1df9e0df300e3abf8b337beb9e0df3eb33f3df8e0df3eb06b0001ff088f0070103c1fc7b017471892dfddab30abf02f3df0fc2df088f00103c1fc7b01739718b1df0ebc605d6bbc7bd44df8c8c02ce93df5c6b5bc3038bfc7b0b3f1f3eb1e36b1dfbc3103c1fc7b0b17337100d2df0e03c1fc7b0170dd93df710e233d7f3a233138382313af30001ffa8d2df2393f0ead7faa13f1a480d31ab5b1df7d2df2ad7fd7fa26b940df6bd7fd7f6b2b44df42f8c42f8c42f8c6b2c6b2c6b2c6b6b4b6b2c6b4b1df6d2df3aad7fa25f8b38bd7f8baa44dfad3add7faadaad38b0e38b34b8b3ad3b1df1352525f3d64df25f3e16e83e183c0e82b1df1352500f33b0001ff00f3e16e83e183c0e804040e070755f55f0f40001ffbd3e0a0a0e04864df2c0001ff453dfa0 37))) (by decide +kernel)
def Zgc : List Zj := Zm Ze 256 9 [0x4081c34cc0c12,0x4082c1c14cc0c12,0x4081c156c0c12,0x4081c38a80c12,0x81c34a80c12,0x4081c34a80c12,0x82c1c14a80c12,0x570081c14a80c12,0x4081c385c0c12,0x4081c345c0c12,0x4082c1c145c0c12,0x4081c17a80c12,0x450082c1c480c12,0x420082c1c480c12,0x4202c1c480c12]
set_option maxHeartbeats 0 in
lemma ZnL : Zd Zg Zgc := capStep Zz (Zl 284 887 0 (Zb Zh 297 (unW 0xdc4cb92df60ffb0001ff70f70fdc67f92f1bf7af70f4a3df92f1dd92dfdf0001ff1daf3dfc92df70fbf0001ff09f3df04f304f330333c1fc7b0b3273f17373713eb1dfa92df73f00d30abf70e1fdf08f3df0db1df04f8c73f73f605f02c2cbc5d8c0001ff6b2c2c7bd3f0e5c73f0e5c0e1fdf02cfa0001ffa00001ffcb2c2c5c05c73f73f300e3abf8b337beb3eb73f3eb3eb036f3dfaf0df33ebeb3dc2df00274df0e0bb0088f0e40df003090093f3e00d32a3df0cb1df0cc2df004f0940df0e0dcf05d0fc7b0054df3e05c002c01a3df05c00ac2df940df8ce40dfe40df0e40df940df07b0001ff0940df0fc008c46f08c050df005f0e0054df02c8c2cfbf8ce40df2c02c02c353df00bc2df0088fe40df0030f4f007b3e0eb0eb3f93df300bb1df174df310733c1fc7b0b32417373713992df9e0dfab30abf5f3dfab1df9e0df9e0df605d05f5dabf6b2c2c7b5c5c0bc4f3dfcb2c2c0 43))) (by decide +kernel)
def Zgd : List Zj := Zm Ze 256 9 [0x450081c480c12,0x4200840380c12,0x40840380c12,0x450082c1c380c12,0x420082c1c380c12,0x4202c1c380c12,0x4d8081c380c12,0x4204c081c380c12,0x44c081c380c12,0x450081c380c12,0x4b4081c380c12,0x48c081c380c12,0x47c081c380c12,0x4081ca00c11,0x4d8081ee80c12]
set_option maxHeartbeats 0 in
lemma ZnM : Zd Zg Zgd := capStep Zz (Zl 284 887 0 (Zb Zh 281 (unW 0x3c1df3003310dfa8edfa6fa8edfa6feb3ebeba6f1e31cac1c62fc3f701df7bac1cc3f1c1cacac5c0001ffc30001ffc3f701dfacac1c1cacdd0001ff4f0001ffc3fda3df701dfac1c374df253df80f30038b1d0df80feb3eb3ebeb3ebeb80f2e3850001ff0ae1df03300f4f1e07b07b0e0eb0eb1e030ca3df0dc30038b8bdcbb3eb0dc1e3dc300e39f0001ff38bdc37b37b0b3ebdc03104df501df3300af1df0330d1fdff4f1e07b07b254df0e0eb0330ba3df9f1df3f3fdf0001ff6cbb1d004df1c1df3003f4ff4fa6feb3ebeba6f1e3dc4cf92df60fb9adfdf0001ff8b92f70f4b0df70fdc79fbb92f8b7aff3f8a3df1d1a2dfdf0001ff6c1def3df0a2dff3fcf0001ff0dc0df3df0c1df34bf40f8b38b40fa4f54f2bf8b41f154dfbb3bb41f8ba4f41fbb38b0e34b8b38b38bfb1df358d8ba4fbb3bbbba4f1d336c2bf3a3fdc60f06c1c70f59f0001ffe01dfdcdca0dc0bc1cfe01df6a3dfdc0 44))) (by decide +kernel)
def Zge : List Zj := Zm Ze 256 9 [0x4204c081ce00c12,0x44c081ce00c12,0x450082c1d9c0c12,0x4b4081e5c0c12,0x40840980c12,0x420082c1c980c12,0x4202c1c980c12,0x44c081c980c12,0x48c081d400c12,0x47c081f040c12,0x4200840340c12,0x40840340c12,0x450082c1c340c12,0x420082c1c340c12,0x4202c1c340c12]
set_option maxHeartbeats 0 in
lemma ZnN : Zd Zg Zge := capStep Zz (Zl 284 887 0 (Zb Zh 252 (unW 0x1b4c7a2df6ff0001ff92f92f70f1b1b6bbcf1b5b3df92f1d9a2dfff0001ff070f6c1d704df8a2df1bef0001ff0dc0604df7c1df2ea0001ff26b5d5da4fa4f54fa4fa4f6b2854dfcb8ccb8c6b8ccb2c6b5d6b5d4b5d2c6b2c6b6c1df2c50b0001ff2ca4f2c54fa4fa4f0b0001ff2ccb1d724df6b0e5d2ca3f80f30031d0df30f80f30f3eb3eb3eb74f3ebeb80f3330f33a50001ff0be1df080f80f00940df030f2e01c3e0384df03b3df0e0df1df0330d1fdf4cf1e07b07b0654df2e03309dc9b4a2df60fb9adf0de7f92f70fdc79f92f8b504df770df0d1d5a2dfef0001fff3f6c1d404df4c1df3a9f40f8b38b40fa4f54f32bf54fa4f8b12f554dfbb3bb12f8ba4f12fbb390e34b93939dc30038bdc3bb30dc1e33a2df0def0001ffdc0304df0cf1df0dcdc0d1fdf4cf0e0354df2e02c2c02b3df0bf1df2c92fc8f2d0001ff1d204df 41))) (by decide +kernel)
def Zgf : List Zj := Zm Ze 256 9 [0x4d8081c340c12,0x4204c081c340c12,0x44c081c340c12,0x450081c340c12,0x4b4081c340c12,0x47420081c340c12,0x48c081c340c12,0x47c081c340c12,0x450082cb0140c12,0x4082cb0140c12,0x408b0140c12,0x420082c40140c12,0x4082c40140c12,0x4202c40140c12,0x44c0840140c12]
set_option maxHeartbeats 0 in
lemma ZnO : Zd Zg Zgf := capStep Zz (Zl 284 887 0 (Zb Zh 294 (unW 0x150001ff5002df31ab1d0df9c193ffd00fa4f4c54f39ffb164dfbb4bb33190d1df4cfa2df293f33f2cf0d36ff54df79f10eab1dfc1df4cea2df23ab9c193ff0f2cfcc00fa4f36f54fe54df79f4bbab31ab0b2df8dc74dfa4f1dabec1df1372f1e12f0f00f339f00f112d54df43411442e13c2e1dc1df9b760001ff4c2df238d72f193ff0f4c00f9be4f40fc54df40b0d31abca2df0dd1f1cff14df72fac1df01f600df0df5d6b30f80f7b80f7b30f80f80f5c5c26f5c5c074f5c05c80f4f0001ff2c6b30feb3df5c6af0ce1df001f5c005d0fc7b07b30f2e05c3e02c0110001ff02ca6f8c6cb8f5ce9f19fe1bdffc0001ffa3f1b6005d6bdc7bdc7bdc1b1b8c05d6b6bcb3dfdc1b605d65dbf0001ff2c6b2c7b2c7bdc1b1b2c00bca04df1b2c2c00ff1df01b1b0d1fdf5d0fc7b07b00954df1e02c2c0bb3df0ef1df2c1bea0001ff02c1d0001ff1d904df8c1df6005d6ba8edfa6f7ba6f7ba8edfa6fa6f5c26f005d6b6b7b3df 45))) (by decide +kernel)
def Zgg : List Zj := Zm Ze 256 9 [0x3ac040840140c12,0xf0040840140c12,0x4d8082c1c140c12,0x4b4082c1c140c12,0xf134082c1c140c12,0x47c082c1c140c12,0x4d82c1c140c12,0x4204c2c1c140c12,0x4b42c1c140c12,0x534202c1c140c12,0x474202c1c140c12,0x47c2c1c140c12,0x610092c1c140c12,0x420092c1c140c12,0x4212c1c140c12]
set_option maxHeartbeats 0 in
lemma ZnP : Zd Zg Zgg := capStep Zz (Zl 284 887 0 (Zb Zh 180 (unW 0x1b4c942df6abb9adf41b2cf12fdc1b41d1d1614df441db42df40dc6c1da3f514dfa42df440dc0414df6d1df0bb2df00e6fdf030fe7f0030f0e6fdf0074f070e00d30f4c3df0ab2df079f92f79f91fe9f1d014dfa3f9b2df92fe9f1df04df1d08b2df0093f1e0ab13c3df202df7b2df98f92f5d0001ffe04df06b2df00d3fa8edf93f00a8edf007ab11c3df5d1df53e6fdf0080f007e6fdf1c80f74adf5300dcbb3b2dfd3fe6fdf00a6f223313a4f354f23353bb23130f358f239c7cbdf0e12a4f200f88f240f00f2564df2415cdf2119c88f1 27))) (by decide +kernel)
def Zgh : List Zj := Zm Ze 256 9 [0x4da6c081c140c12,0x66c081c140c12,0x7b0081c140c12,0x4b44c081c140c12,0xf04c081c140c12,0x7b4081c140c12,0x7b8081c140c12,0x48c20081c140c12,0x47c8c081c140c12,0x5448c081c140c12,0xf08c081c140c12,0x7bc081c140c12,0x570081c140c12,0x460081cb80c11,0x460081c147011]
set_option maxHeartbeats 0 in
lemma ZnQ : Zd Zg Zgh := capStep Zz (Zl 284 887 0 (Zb Zh 310 (unW 0x6606005fbf4bd1bbd0600ac0acac01b0e0cc0052d033fbd006004710001ff5ee0001ff4d0001ff1baf0001ffbdac00553df066060053e0001ff00fbd1bbd00b1fac1c0055f55f1c1c01c060e0a0a0e06007ca10001ff5be0001ff1cf1bcc3dfbd01ca0bd1df3903033c1984dffc7b37b3bb37373bbd40df3130f3301f10733c101ffc7b37b30b37373443361f33f9f3498fe7f380f7b9df0e3bb3bb80f398f3346ffe1df0406e0001ff00b00d14df046f84f30080f0774f46fde1df030ab46c053f0e9f1db14dfa3f1b3003c11bfc7b37b3bb379c0e10701015cdf3c10fc7b07b074adf0e07314302df98f3d1fdf93f3dc3764df30398f3d4f300dcbb070703c10fc7b07b0e073112f0f02df037ab3c193f0fc7b07b0e07319c3dfe02df300a6f 37))) (by decide +kernel)
set_option maxRecDepth 16384 in
def Zwi : List Zj := (((((Ziq ++ Zir) ++ (Zis ++ Zit)) ++ ((Ziu ++ Ziv) ++ (Ziw ++ (Zix ++ Ziy)))) ++ (((Ziz ++ ZfH) ++ (ZfI ++ ZfJ)) ++ ((ZfK ++ ZfL) ++ (ZfM ++ (ZfN ++ ZfO))))) ++ ((((ZfP ++ ZfQ) ++ (ZfR ++ ZfS)) ++ ((ZfT ++ ZfU) ++ (ZfV ++ (ZfW ++ ZfX)))) ++ (((ZfY ++ ZfZ) ++ (Zga ++ (Zgb ++ Zgc))) ++ ((Zgd ++ Zge) ++ (Zgf ++ (Zgg ++ Zgh))))))
set_option maxRecDepth 16384 in
lemma Zav : Zd Zg Zwi := (Za (Za (Za (Za (Za Zpg Zph) (Za Zpi Zpj)) (Za (Za Zpk Zpl) (Za Zpm (Za Zpn Zpo)))) (Za (Za (Za Zpp Znq) (Za Znr Zns)) (Za (Za Znt Znu) (Za Znv (Za Znw Znx))))) (Za (Za (Za (Za Zny Znz) (Za ZnA ZnB)) (Za (Za ZnC ZnD) (Za ZnE (Za ZnF ZnG)))) (Za (Za (Za ZnH ZnI) (Za ZnJ (Za ZnK ZnL))) (Za (Za ZnM ZnN) (Za ZnO (Za ZnP ZnQ))))))
def Zgi : List Zj := Zm Ze 256 10 [0x4081c140c11dd,0x4081c140c108029,0x408140c101829,0x4081c140c105429,0x4081c140c106429,0x4081c140e741029,0x4081c140c581029,0x4081c140c241029,0x4081c14241029,0x4081c14700c1029,0x4081c14880c1029,0x4081c380c1029,0x4081c340c1029,0x4082c1c140c1029,0x460081c140c1029]
set_option maxHeartbeats 0 in
lemma ZnR : Zd Zg Zgi := capStep Zav (Zl 284 555 0 (Zb Zh 904 (unW 0x60660603c057cfbdbd1bbd060fc0b1fac7b0acac01b0060ec070a0a0e0607b0001ff050cff0f47ff2f1bc31dfbdac0a0c431efc431ef66066fbac6008e0001ffed2df60e03e6ab0ab65f3cab65f063f060acac0fc0b1fac7b0ab002d6aaf0a0ec070ab0e066054b0001ff640001ffdddcff0f0ab250001ff65fac0a000e60ab0e60060e02e65d65dbdb1fb1f7bb1f5d7b62d6ccf6f90001ff260001ff5dbdb1f7b0e6ea0001fff2f5d540001ffbdb1f7b0d0001ffe20001ff665d7e61cac86f62f86f301df1cb1f7b86f7b1cacac39faaf86f301dfb1fb1f7b1cacc8ff2f86f540001ff301dfb1f7b0d0001ff421dfac1c86fac1c903dfb1fac1c7bacac1cacac1c04faf30df4f30df45b5a5b9ba5b4699baec95ec3c9ddf30dfec4fc5b7ba4a0f7424f74f30df7e30df5b79494971f45b427f5631ef840001ff7a04fa44f1f5baec96ec6aec47944606013f40605bac05b077ec0fdec3c020fbdec4fc07b06067ec4e8f7ec4bd7ec01c7608b0001ff44d1f45b0ec04c4ec4721df7ed2df0600e6006700e656d531ef6669fbd650f602f65bac1c5b1c5769f75b766b5f03f69fd9fbd5b1c9b7be650d531ef6069fcb0c2f65b05bac05b067160001ff0e769f0e75b0e724f0e73c0e7fc77b76097f03f69f3afcb5b0d4f0e7e4f0e70600e60060e767066cb0340df0340dfcb0505b20f05b00e74c7e5f1e760e73c0e7fc77b7cb0f6f03f340df550001ffcb5b05bf7703f0e70cb0ae0dfcb5b00d51df77fa2df76bf0e70610001ffcb60601b2060acac01b0060a0a0e0606b0001ff0e2f23c05bd44f2fc07b0ec0706609298af290900600e6006002e60611b10607cac01b10604041006624f11a20001ff17c1411b0001ff71fb4f13c1bd0df1fc07b1ec0710601160060e061616025216a0df12543f7c543f7c12554c4f41443f2197f1ccf17c14162c4f13c16a0df1fc7c7b1ec471ed2211fb7c210f4221136f2613b56d54b6dcc4b3b5d4fd1f9b6d4b3bbaf2de2f34f6d4bf6f8bf44f3bebf71f37f6d4bf6f5af20f3bfb6d4bd1fcc3b03fe8f3b44f34f3b201e3cfc57bfc20f7bfc7b0e74c77e5f3c3cfc7b214c13c20f3cfc7b27f5631ef520001ff760e7cd0001ff0e71e3cfcfc7b7b020e3c5bfc7b20f77011e1f0e70e611b10e67cac1c1b10e64fb4141c6619b119b17c1410e61161661661 106))) (by decide +kernel)
def Zgj : List Zj := Zm Ze 256 10 [0x420081c140c1029,0x474081c140c1029,0x4081cb80c1029,0x4081c14701029,0x4082c1c140c1031,0x4081c140c1031,0x4081c140c106479,0x4081c140c1079,0x408140c10183d,0x408140c1018be,0x408140c101882,0x4081c380c1082,0x4081c340c1082,0x4082c1c140c1082,0x420081c140c1082]
set_option maxHeartbeats 0 in
lemma ZnS : Zd Zg Zgj := capStep Zav (Zl 284 555 0 (Zb Zh 738 (unW 0x621df9053c0e15fc7b97bbb53f93973e5f95f9c1fe3f11c1fcc0001ff1146adfc1f0e9df9112f1319c1b0f10b20001ff00bb3c183f00fc7b07b0dd4007e5f95fc1fc1fc2fd1f091c1fc4f27f01f1df21edf021edf0ccebf00a33df00707ab0e0521df2020530df6b3e7b05c0dd5c0e5f5c07b95f7b20c1f4c6bc1f6bc4f6b7b7b27f5c0f1df5c21edf621edf05c0a13df5c5c05d6b5c01e7b421dfbb0f4f0f4f86f2e7b0eeba0febebe5febeb0e7b1c0c1fbb8bc1ff4fc4f86f46adf7b7b27febfe1dfeb1c0eeb203df0eebf4f0eeb1e7b321df12525520dfa20df50f520df0e840e895f811120001ff1e127f8184e183c3b0e8a42df0e86d0e81e3c221df5bf1252587f0b50f87f0e840e895f811fb2e183ce10001ff3e1014df81821edf3b21edf0e8ae0001ff0e86d6d1e82d56d54b6d54b4554c2f6d4bed1ccfb16d14121fc4f1fd516d6d142d1df1552df1512d14b143c3c6561f70df16514f7c514f7c16554c4f41414fa531ef61f0f11517c1411531ef5120f1bd0df117c1460731ef1601e10507c50110c2f0401100a531ef7e1d8f4e17c0e14be160e16665fab65fab65f69be0f78f8de0fab65f69be8f44f4cab65f78fe0f6ccf4c03f9babd4f65f78fe0fe1f4c060001ff66ab65f65ff2f78fe0ff2fd4fd1f9b5af6a431ef6ab0abbcabab65f083f09b0bc5078f05cce0f0ab00ebf0a044f0ebf0ab0e0605edbc4cf2f9b0ab2d65f78f0a0060001ff066ab65f65f1bf2e09b47f1e61bbd0e6f1fac1cf1f1c66ecfdeca40001ffbdec1c66fb0001ffe2f1b35fbdf1f1cecb21df643dfce61bbd66fcac1cfc1c0e6f1f5bf1f5bfc5b66fb0001ffe2f1b141dfbdfc1cf1f5b543df9e64fbf2feca01fa61f43c61f1f0df461f45b4cafc5bb1fec7ba5ba0fa61f44e2f7a0f761f1f0df7ec5b701f4ec4d40001ff49c0001ff461f84f45b44420001ff7ec46aa01f61f44f1f5baec47a446954c1b59b9c9c3c9c5cc1e9c1b531ffc9b1f9b7b31f4b0dff0f31f9c9c1b2d4cec978afc8f2d9c9c4b0df31f921ff0f9c2d9ce4f9c931f9d10001ff8e0001ff96410001ff61bf0f2af1b0e9cfb4b0df1b19fec0001ff1b9cc1b 98))) (by decide +kernel)
def Zgk : List Zj := Zm Ze 256 10 [0x18004081c140c1082,0xf004081c140c1082,0x4081c14881082,0x474081c141082,0x408140c101886,0x408140c10189e,0x408140c10541a,0x408140c10641a,0x408140c58101a,0x408140c24101a,0x4081424101a,0x40814dc0c101a,0x40814880c101a,0x408380c101a,0x408340c101a]
set_option maxHeartbeats 0 in
lemma ZnT : Zd Zg Zgk := capStep Zav (Zl 284 555 0 (Zb Zh 636 (unW 0xa31df020001ff3b67f0e4b3bdd8afba0001ff2d4b4b3bc20001ff18f4b0001ff29f4b4b8c0001ff08f3b740001ffdafd9f0e4b8c0001ff4e1df931df420001ffdb35f0e4bdbddeaf77f2d0e4bdbd20001ffa5f0b0001ff29f0e4b8c0001ff08fdbb40001ffcb0001ffd9f4b4b8c0001ff3e1df831df435630df5a30df35a30df93599344f3934b94fd83412df84489319313904df127f818413141418731df4cb5cd5cdcd9bcd3b49b0e4e1f46d44b44dd84830001ff844841b52df4141943c14184214df14214df1615df41014df818531df830001ff3b53b54dc90df20f4de4f8c90df83b030001ffdcf4afc20001ffc90df4deb0001ff4af83beafa5feafc90df4d912df8431dfe30001ff3b53b54d0bc7f4dbf8df3b88f40001ff0e8c90df0e810f0e86d0e83b4cb0001ff0b40b4f30001ff0e86bf890e83b40b4cd4bbf0e8a22df0e8331df340001ff0b5cd5790df0b20f790df0e8e6ff30001ff0e895f83b0e86d0e80b42c0001ff0b40b4830001ff889c0001ff890e8cb44cedf0b4cd446f88822df0e8131df0bf1125257c7c57c210f2e496f3b11d30001ff3e1152df0e16d0e14187e13c0e1031df135257c357c210f430e411bbcdf902df3e13b0e16d0e14187e13c0e1e21dfc7f1eaf1252500f00f500f210f2e4110bf3e109bdf3b3e1214df11e42df0e16d0e14181d21dfebf1760001ff12525c5fe60df5c5f210f2e411ed3e1511097dfdf1df11494df11214df113b0e16d0e14181921df3543544e5f343e6f45b55b395f495f5b32f1df0e5b34c1fc1f933c1f33c1f34435b6e75b77821df351e15b55b355b113ee1df9933e5f0e1395f5b9127f10e9df127f10e9df127f27f11d84df127f16e75b7720bb3c1fc7b27b2bb272723e5f95f91c1fc1f227fbb36327276230e21c60f290b3c0e1fc7b97b21c979723e5f95f96f1193cf17abdf9916130e112f1 86))) (by decide +kernel)
def Zgl : List Zj := Zm Ze 256 10 [0x4082c140c101a,0x46c08140c101a,0x42008140c101a,0x47408140c101a,0xc40408140c101a,0x1800408140c101a,0x2280408140c101a,0xf00408140c101a,0x42008140c1a,0x4082c1c140c10d6,0x4081c140c10d6,0x4081c140c581056,0x4081c140c241056,0x4081c14241056,0x4081c380c1056]
set_option maxHeartbeats 0 in
lemma ZnU : Zd Zg Zgl := capStep Zav (Zl 284 555 0 (Zb Zh 742 (unW 0xa41df3bcda0df8b38b43f43fbc43f8b59fbbf0b9c7df30bda0df8b43f43f0b38be3f21f3f0001ff33cf3a10001ff8b43f38b38b1c3c62df8bf4f3fa0df8b68f37b8bf1f3eb8b941df25220b225caf0bc7fcaf15f2f7f0b0baa0df215f0b22e3fa0f0f0001ff0b3cf2700001ff20b203f0b262d20001ff2c3f2ba0df25b0b1c2db2df0b72841dfbbf0bbf8df2440b4240bf7f3f7f0b417c0be3fbb43cf442210001ff0b3160445b0ec44772fe2df0b3771741dfbcb48df0b0be6f34e5f95f20b41bc0be3fbb43cf43082df0b310b0445b0ec437ec0b3771641dffc1df1201e1050bc9b0110a62df04011009e13c0e1fc17b141710450001ff0ec1df00bcb01df183f0e050f2e0ed50be0001ff402dfab2e0341df0e1df920f8d59bb0f56c956cb0f37f6ce2f9b59ebf71fe8fb0f6c4e0001ffdd9c120001ffb0f6c5f0001ffdd3bc10001ff3b39f3b6d34b3b4b3b23b3b3db3d3b3d30001ff3b83b23b3b30bdb0b93133219f0e32323b310e232db2cb23b43b2060001ff3b23b6d24b3b4b3b23b3bcddb3dbf8df3b8848489210e2862df4242483b21221edf224242483b710001ff93b5f333b934b94b923b3b3db3d93522df98923b3b30b40b96f3b1193137abdf193121317c141c50001ff3b041df3b710001ff3b2b5f3b23b6d24b3b4b3b49edf23b3ba7fdb3d3b2d30001ff3b83b21edf23b3b4cb43d923c1211f6f4c1a7f14109bdf3b111d0001ff35f1a7fa7f147e1df1f31df43b3f2f438dcd2dcd6d34b44b4303fcd4e2f8e6ff20001ff88448349313662df0e343480e431432e48e31dfc00001ff93f0f932d2db0f2d6c934b94b93f6f6c457f0b938930bb0f0b932d1bbcdf97f11936c193910001ff1252df19c1b0f141d31dff00001ff3b35dd38dccf60df9b1af6d34b4c4b1af4cedf3f6f1af4150001ff0b4380b34cedf0b40b311e9c3c0e9c1131312d0001ff1097dfdf1df11f60df141a10001ff5640001ff710001ff3ba0f3b83f3b2dc0f23f5c0f6d23f4b03f4bc0f3bdd29f0b0001ff150001ff42b0001ff89b23fc0f3ba20001ff539f2d8b0001ff320001ffccb5f9bb0001ff1250001ff23fc0f8c0001ff08f3be30001ff8d6bfe20001ff71f6c0001ff1a40001ff23fc0f8c0001ff5e1df 102))) (by decide +kernel)
def Zgm : List Zj := Zm Ze 256 10 [0x4081c340c1056,0x4082c1c140c1056,0x420081c140c1056,0x3c004081c140c1056,0x18004081c140c1056,0xf004081c140c1056,0x4201c140c1056,0x420081c140c56,0x4081c140c113a,0x4081c140c581066,0x4081c140c241066,0x4081c14241066,0x4081c380c1066,0x4081c340c1066,0x4082c1c140c1066]
set_option maxHeartbeats 0 in
lemma ZnV : Zd Zg Zgm := capStep Zav (Zl 284 555 0 (Zb Zh 672 (unW 0x7bf0bc1df0767df061dddf1b183f0e014f00c2f1e096f0610fe92df091d02df2dc23df0066f00101ab2e062d5c1df6601dddf601b6b14f14f014f1b009b6d4f08c08c0e096f0e6992df6b6bc02df6b14f14f08c0e13dfba0001ffd62df05d6b1e0df068f07b005f05c0ac2d4c1df1c038adf1c062f8b014f062f00ac0a0a014f0096f1cac1c692df8b8bb02df8b14f0a01f0001ff45fc62df0f4f8b0e0df014f07b0f1f0eb062d3c1df65038adf601b2010f6ac015fac01b0501b0e096f0e6392df22a02df215f0e1f630001ff07c0001ffa5fb20001ff0c3f2dd0df05b01c0fb2df07007c1df0038adfc7f0e0bf8df004040e0ed0410096f06440d92df091bb040e0ec00770ec0077106c1df038adf0e0e6f40e5f95fdf8df0df8df0410096f00e491bb040e0ec007be2df00771551df351e61f25f1f35f1f61f61f210f461f461f61f4411dd113cf61f161f1141160e170e13c0e61ffc17b1417b135bbcdf3e3fbc9a0df13cf351e3f3bbcdf17c5bc35bc45adf3e3f4ce3fbc7c14ccbb3bb2d9df3e3fbb414bb3119a0df1313c1f1392e128d7c39911250f4391144bbcdf1e3f1e3f1bbcdfbbcdf1145adf1e3f12d9df1e3f7e12767df2331f7f343f3bc2f7f33530b2f7f31bbcdf333cf33232360f322331e1343f3bc233534296f11bbcdf313cf17abdf330e1313120e311343f3bc233672df3420e1e3f313cf3e13131e41df3539b3e15343f3bc30f0001ff37c0b3434311902df113131319c13131920001ff3a1dfbc767df236a0df183f0ebc43fbcbc34f40be3fbcd4fff0001ffbc313cf802df6630663101abbcbc0a0b41df2bc26b1b0df6bf7fbc43fbc43f43f6b29b5bf8cbc8c6b8cbc26be3f21f53f0001ff3cf6ba10001ff6b43f6b8c6b62d62df6b5d6b1b0df6b43fbc7b6b05f8c5c6b 83))) (by decide +kernel)
def Zgn : List Zj := Zm Ze 256 10 [0x4b4081c140c1066,0x420081c140c1066,0x180081c140c1066,0x4081c140c13c6,0x4081c140c12fe,0x4082c1c140d0412,0x4081c380c5812,0x4081c340c5812,0x4082c1c140c5812,0x420081c140c5812,0x18004081c140c5812,0xf004081c140c5812,0x4081c14885812,0x474081c145812,0x420081c140d2412]
set_option maxHeartbeats 0 in
lemma ZnW : Zd Zg Zgn := capStep Zav (Zl 284 555 0 (Zb Zh 638 (unW 0x361df905959455b9d0001ff90bb53f9393e5f95f12f53f353f9c1b0f53fe3fbb9752dfcb0df93c1f3c1fc1f1f51df35ecbfcdf3e6fbc13f4e5f34159df3e6f45b55b395fec95f5bd48df3e6fca2dfe6f0e5b3e75b7734ec33c3ddf3e6f33512df435b0e7e51df35340df4345b55b350e5b38a2dfecec33e5f3ec4395f5b3e75b77340e3412df435b0e7cb0bbbb45b8b0dfbb0cbbb47bb7bbbfcdf3bbe5f95f6bbcb2ce0df60fbb40b332cbbb0b0b6a2df0b45b8b0df0b0cb0b470b70be6f34e5f95f630b70b760bcb17c60f96f040b331c51dfbb09bbb5bb44cedf55b8b0dfbb0fbfbb6b0df53fec347c3ddf34e5f95f1b53f9c1b0f53fe3fbb4652df5b0df0b3c1f3c1fc1f107a1df00bbf49df340df083f0b48df008b0df0e0e6fbc0ec007e5f95f60e0600707ab0e07a2df0b0212dfd30001ffee2df0b51dfcb0cb0de0dfbcbc8b0df08b0df8b0df005c0e6f21f5c5ce5f5c0095f0665c05c05d5c5c08b0df07b0cb04a2dfbcde0df112dfcb8b0df0d30001ff5c0de2df5c5c0a51dfbb0c80df0bbbc08b0df0c80df00eebe6f21febebe5febeb8b0dfebeb1c0eebf4f0eeb68feb7beb0b03a2dfbb0b0b012dfbe0df0b0d30001ffebebce2df0eeb06a1df00bb89f083f0e0ed0e0a500e5f95fab0e01a2df0b0f02dfabc0001ff06361e10e63ac1c110e6341144611f92df7e160e16d0df0e13c0e1fc17b1417166038adf1e1060cdac011060401100611c1f11c1f0e1b84df1141170e1e33df0e13c0e1fc17b1417b13338adf2e13663ac1c11366341144bb8df196f12dddf196f96f11ba4df196f1d39df196f6e1a00001ffdc1df160538adf1e14c914f904c392df90bb8df91e3f11e02df11c1fc1f30e19c1b0f141a00001ffcc1df160038adf1157c14f9b04c292df4096f1b7e17c141 82))) (by decide +kernel)
def Zgo : List Zj := Zm Ze 256 10 [0x4081c380c2412,0x4081c340c2412,0x4082c1c140c2412,0x420081c140c2412,0x4081c145c2412,0x4081c14882412,0x4081c382412,0x4081c342412,0x4082c1c142412,0x420081c142412,0x47c081c142412,0x474081c142412,0x4081c162412,0x4081c155412,0x40814ec0c12]
set_option maxHeartbeats 0 in
lemma ZnX : Zd Zg Zgo := capStep Zav (Zl 284 555 0 (Zb Zh 669 (unW 0x30001fffb1df55cd5d7fcd77fd7f13f113f1cd146af848484891919113c1982e61bbd0e65bac0e5b6e7665e0001ff2d0001ff1bf20001ffbd5b5b772e61b4e0df0e65bac0e5b6e76692d0001ff9522df4e0df5b5b77d61df6433fabba13f4c3f43f0df4bbe6f45b2d0e5b02fec0e5beb0001ff0e5b3e75b770b4ec46e0001ff4bb44322df45b5b0e7c61df6bb5ddbb9b8d89fcf0dfc3fbbcf0dfcf0dfbbf7fcf0df5b9b0e5b02f4c5b5bf7f5b2b0001ff0e5bbfcdf3e75b770b830001ff4d0001ffbb6e0001ff0bbbf7f0b0b222dfcf0df5b5b0e7b61df6bb50f9bfbccbb9b9b76f76fc3fbb54c76f76fbb76f1b9b06f5bbb02f4c1c06fbbb9f06f76f76f9c0001ffbb753fbb53f76f53fdb0df53f0b03fe3fa0f67f0b0bdcf76f122df76f0b06f0b53f040001ff659a1df1e6bd01bbdc3f1bbd049edf060acac05b002fac1c01b09b37f0ac0001ff0701b0e06f30001ff09bcd0001ffc10001ff21f5e0001ffbc0001ff01bf12dfbdac02c2df0961df1e6bd61bbd02f02f1c02f1b1cbb0001ff5c1b5c02f5c6640001ff67af5d0001ff1be12dfbd02f1c20f5cac1cac1c62fc3fef0df1c02f1cc3f1c5ebc3feb02f02feb1cacbcf5d0001ffc3fd12dfef0df02f1c0c2dfeb861df0ba69f40b45b55b5bcc0e5b644caec49b0bc3f4ab2df69fec41e5b3e75b770b40b44c12df45b5b0e7761df0b504f9f0df0b9f0df5b55b5b50e5b60b5260001ff19f0b9b0bc3f0b59f0df4af9f0df1e5b3e75b770be1ff2f0b18f0b0beb0001ff9f0dfb12df9f0df0e5b1e7661df650bb5bb5bb4cd0001ff5b02fbb0bbbf8df1b4ecbb4753f7bb53f76f53fdb0df53f9353f753f7353f9c1b0f53fe3fbb4852df76f0b0bc1fc1f53f31d30001ff08a1df0060c3f049edf0e002f0029ddf00a0ec00707a0e08d8f0001ff00ec00707ab1e06b2df0b0812dfa07f2df0461df6606bd01bcb02f02f002f1b029ddf65c0b20001ff5c5c01b5c5c002f05c0123df5c5c05d5c5c068f07b06a50001ff06bfad0001ff1b712dfcb02f0d9f5c5c0fa0001ff5c5c0acbb01c0bbef0df002f0c3f0bf8df1cebebf30001ff0eebc3f0eeb02f0eeb803df0eebf4f0eeb02feb7beb1c0bb0b0b612dfef0df0b0d9f0eeb5f2df0eeb 102))) (by decide +kernel)
def Zgp : List Zj := Zm Ze 256 10 [0x4081c15200c12,0x4081c14cc0c12,0x4081c14a80c12,0x4081c145c0c12,0x4081c38880c12,0x4081c34880c12,0x4082c1c14880c12,0xf004081c14880c12,0x4082c1c480c12,0x4082c1c380c12,0x420081c380c12,0x474081c380c12,0x420081c980c12,0x4082c1c340c12,0x420081c340c12]
set_option maxHeartbeats 0 in
lemma ZnY : Zd Zg Zgp := capStep Zav (Zl 284 555 0 (Zb Zh 802 (unW 0x971df62c59b1b59b1e5d5bc0001ff1e5d31f2c7b31f7b6c31f31f6c0e5d1b84f4c05f2c5c210001ffbf0001fff0f5d5d31f6c2cf6fe3f21f5d8f5d18f5dfc0001ff5d31f2c6c2cc1fab0001ff651b1df1e601bbc5d1bbd0e0fbce0f068f07be0f7b0e0f1b0060a005f05c0a0e060520fbc8d713df4b0001ff01b932dfbde0f0a0871df9359355770dffc0df937c0001ff9fc0df93fc0df31f31f6c331f6c770df6c12fe4fbb93a9f93bb12fbb31f12fbb39e3f49f933f52dffc0df99393c1f9771df1c3dafa39c7dfa1d0dfaf4f34f0df41f39c7df41fa9b0dfb8f9b0dfb8fa67febe6fb5febeba4f0dfebf1faeb3af1f3bcf339c7df335c0001ff41f3b8f3cf0001ffeb671df1c359b359bf3f2bff4f358b0001ff2bf2bf32bf2bf31f31f6cf3f6cdcb5fbbf1f3ebbb3e1fbbf3fbb31f31fbb303fe3f21f67f33a5f2bf632df2bf36c3c1fbbac5fa1df1cac1c1c0f49dff3fbcf4ff3f401df0e0f0e0f068f07be0f7b0f3f00ac09c7dfa0f1f0eb0a0e0f001c0520fbc8dff2df8b0001ff0f3f432df401dfe0f0a0ac5da1df1cac1c1c070fbc70f70f011df0e0f70f00ac0a0f01df0520001ff0a0e0f001c05edbc4c9f2df8b0001ff070f332df011dfe0fe0f0a004fa3313250df3a8f04f363303f0e304f0e34e2df23360f37370b3273f31327fbb3aca1dfaa3f30df183faa5b250dfaa8f6e2f0aabc9a39b0aab8b0001ff650dfaa0a9f0001ff47a7650dfa0d311c0001ff27f0cf0001ff571df04fa940df8c940df8c250df250dfa8f250df940dfa8f62cfba0f05fa05f2c8d05f5d2c97f550df05f8c05f2c7ba8f8cd8f5c8c9f0001ff5c8c550df5c05f8c5c2c8c2c8c2c1c0001ff8c250df2ca8f27f5ccf0001ff5c471df3a540dfa341fa250dfa8f540dfa8f1c321faf1f38d3f4f397f150dff1f41ff1f37ba8fad8feb39f0001ffeba150dfebf1faeb3a0e31c0001ff41f3a8f27febcf0001ffeb371df3504f4345b55b333f0e5b63ec9938d33c36bf199fc37b5b6e75b5e734af9349f33d52df9f0df995b35b2e7430001ff5db1df04f9b038adf13f013f40fb9bf1f0cdc20001ff0cd00d0001ff33f24f03c13f10fc07b04035f04b9f04c40df0ec00407fb2df709909491c0001ff49079109df0001ff0171df3589f4345b55b34c0e5b63a0f99c3ec33c3fd0001ff199fc37b5bae739349f33c52df6e0df9935b0e7071df3bc13f434cd5f1fb48df39bf1fcd46345fbc3c314fc37bf1f4cb2df0b430b0e40b4370b3490e3e22df434731334 114))) (by decide +kernel)
def Zgq : List Zj := Zm Ze 256 10 [0x474081c340c12,0x4200840140c12,0x40840140c12,0x40b00140c12,0x450082c1c140c12,0x420082c1c140c12,0x534082c1c140c12,0x474082c1c140c12,0xf0082c1c140c12,0x4202c1c140c12,0x40a641c140c12,0x4092c1c140c12,0x4d8081c140c12,0x4204c081c140c12,0x44c081c140c12]
set_option maxHeartbeats 0 in
lemma ZnZ : Zd Zg Zgq := capStep Zav (Zl 284 555 0 (Zb Zh 707 (unW 0xbbf9b391df51b06d0dff90001ffab01dddf1b03c1b101b66f83f071f0fc07bfd7b07d0df0b0001ff01b0050f0a0001ffab0001ff04070a0a0e099099109a9f9052df66f9090bbf9b291df993332f3abfdab1dddf9e1f966f9c183f21f9dd90b0f31ffd6cea0001fffb0d0001ffbb90453f331e3fb5f9462df66f9c1f381df63521f3ccf2fecfecf3c1eecfe3ddfecf500df71fa6ffc500df7bfd7ba6fe3ddf500df203dfa6f500dfa6fbe7319c361f1311ecfa42dfecf500dfa6f7765d91df66070ab060f49df13f43c13f10060b48dfcdac0fc07bac7b0cd0060440407040e0605549533df10454cd040663663ab0e63bc3c31bc0e63ac1cfc37bac7b1c1b1c0e630b4370b1b0bac1c3693393133742dfbd31c30b740001ff2d5b1df60d21f0eabe2f0eab83f1bfd92f0d84f92fc9f45f92fabab1b4af4c0d100001ff233dfddababc9f92f0dc8f0d1f0fab97fab8d0001ffab0d92f0de3fde1dfa431ef363767dfbc1bbc83f366b68df3ac1cbcac1c1b1c36622edf3bbd23dfbb1bbbacbb0e3767df33bc3342dfbd31c3bba9b1dfa6022edfa3ab7f0df9c7df61f483faae0fa09c7dfa9c7df5b9b0dfab8fae6fbc047a77f0dfaac82df333df34ec0001ffcb0001ff08b1df1e0d23dfa0ab013f083f00e0f1e0f01df1e02a2df1e0a0233df12f0142df0940001ff4c4b1df601b3ab5e1f0eab9c183ffd23fe0f33f0c9f58d92fb0f31f4bf6cd10001ffa0333dfba0001ff453fe3fbcd8f31b5fab042dfc1f940001ff4c3b1df601b3ab0dab6ab5f0f0e72f83fa0f23fe0fe2f04cd01df4c4bfdcfd0001ffa012f0b00dbc50e2fb5f72f910001ffd01df06bd0e611b10e600fac1c1b10e646a2df4141c619113c19191e71dfcc50f57f19c9c00fe4fa4f00f0b0001ffa4f00f1436f71f45a2df414a4f919c19c3c9c9191d71df935939b71f1d0df19c9c7c8da4f9344f9a4f930b0001ffa4f7c1467fbb93a9f93bb414bb31e3f582df112e9c313c1f1a71df68c4d0001ffa01fa26f26f5d1e26f9c7df26f05f8c7b05f7bb8ff7f9b0df9b0dfb8f0e26f8cf90001ff5ce6fb5f5c5c0e26f05f8c5c01f8c05f8cb82df8cf13df8c26f9c0001ff26f9b0df8c8c3f1df5c 100))) (by decide +kernel)
def Zgr : List Zj := Zm Ze 256 10 [0x450081c140c12,0x4b4081c140c12,0x47420081c140c12,0x2280420081c140c12,0xf00420081c140c12,0x48c081c140c12,0x47c081c140c12,0x1800474081c140c12,0xf00474081c140c12]
set_option maxHeartbeats 0 in
lemma Zoa : Zd Zg Zgr := capStep Zav (Zl 284 555 0 (Zb Zh 480 (unW 0x1f6337373fb01f322edfa361f432f7f39b0df3b8f01f31c360ff7f33737bbbfcdf3bbbb80f1e3f7f3301f633343df0e301f3361f434319c7df39b0df3b8f01f31c360f337370be6f30e496f433133c81df63ecd1f38de1f89fcf0df3c311d0df3f7f1d0df5be1f5bfc37bd1f7b5bf7f3de0001ff0e5b7e7bfcdf3e75b7737c0001ff93133f7f33452dfcf0df35b0e7fbb4f5091df9b01f070a0001ffab013f403c13f1013f449edf0e1f0fc07bd1f7b0cdc8f0cd04032f0407a9f704ea2df048f0df0ec0001f4099b10f33df44ed0001ff4cd045f1df01b6336d0df0e344f1b31b39c13fbf32331f36c1b31c360f33eb0001ff353fbb3bb36b0001ff31bbcdf33962df1b3c1f1b6638d012f60354633df1b9c150bdf0e42b0f31f46c1b5b1c12f0dcbf8df1b4473c1fc1f1e3f42862df44c1f881df3d1f3a93377303f9c161f434e3ddff13df331f36c39b0df3b8fe3ddf3bb3737c3ddf30e4377f312d9df33662df43c1fc1f3781df6366fa0f32de2f1b13c311311b71fdcfc37bfd7bdc3a9fdc1b149d2dfbb437bb3bb414bb319c31130e1152df13131681df6366f9372f9c36372f72f3c3dd919372f1be4fdcfc37b97b93a9fdc72f72f12fab0001ff0b937930b12f0b12f0b335f93b5f33fe0001ff72f0e93936f1df9 60))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZqN : List Zj := (((Zgi ++ Zgj) ++ (Zgk ++ (Zgl ++ Zgm))) ++ ((Zgn ++ Zgo) ++ (Zgp ++ (Zgq ++ Zgr))))
set_option maxRecDepth 16384 in
lemma Zkt : Zd Zg ZqN := (Za (Za (Za ZnR ZnS) (Za ZnT (Za ZnU ZnV))) (Za (Za ZnW ZnX) (Za ZnY (Za ZnZ Zoa))))
def Zgs : List Zj := Zm Ze 256 11 [0x4081c140c1029,0x4081c140c1082,0x408140c101a,0x4081c140c1056,0x4081c140c1066,0x4081c140c5812,0x4081c140c2412,0x4081c142412,0x4081c14880c12,0x4081c380c12,0x4081c340c12,0x4082c1c140c12,0x420081c140c12,0x474081c140c12,0x18004081c140c12]
set_option maxHeartbeats 0 in
lemma Zob : Zd Zg Zgs := capStep Zkt (Zl 284 144 0 (Zb Zh 729 (unW 0xe6dd0e63c6f6f63e0df0e61b3e0dffc6b1f67b1e6acac1c1b1c66850001ff671e6dcffd1b3e0dfac1cc02df6e1f69e2f903f3e0df91c9e2f400001ff6450fec71fdd61f43c61f1f0df461fe26df45bccf1ffc5bb1fec7bcd5b33ff1f61f44e1f7ea5dfa40001ff7761f1f0df7ec5b7ac0001ff4ec4b30001ff49d0001ff461f33f45b4444f7900001ff695b4fa0fcc4c9c9c3c9c59b1e9c4b0df9b31ffc9b1f9b7b31f4b0dfb9f31f9c9c77f8dccec97050001ff47ffd9c9c4b0df31f921f5b7df5cc21f9c8d9c44f9c931f95c7df71fc4f5310001ff6a0f6ab65fab65f3cab65f65f23bdf6cce0f78f5e0ffc78fb1f33f7be0fab65f68d6afc8f550001ffecea0001ff78dab65f78fe0f6940001ffccdaf630001fff0f5c0001ff521fabe30001ff65f78fe0fbcf71f610001ff6f6f5dbd5d801dfb1fb1f7bb1f5d7b68d8bf24f21f5d801dfb1f7b6250001ffbb0001ff71f5de30001ff801dfb1f7bbcf71f910001ffac44f86f301df86f301dfb1fb1f7b86f7bac8d5af1bf21f86f301dfb1fb1f7bac550001ff8b0001ff71f86fe30001ff301dfb1f7bbcf71fa10001ff55f30df4f30df45b5f1f5b9bf1f5b4699becec95ec3c921ff30dfec4fc5b7bcd4fd74a9f74f30df7e30df5b794949a0f45b4ee1df7e4f7620001ff656bd69fbf0df6502f5b10f02f5b02f39f769f75b76aaf45f44f69fa40001ffbf0df5b02f7af7b20001ff656bd69fbf0df655b5bd4f0e5b067df677850001ff0e769f0e75b0e77c0001ff0e73c0e7fc77b76b9f49f44f69f840001ffbf0df5b5bc7f0e76e0001ff0e7030001ff4c5340dfae0df340dfae0df5b55b5bc4f0e5b0e7ea5df4c7745cdf0e7c4adf760e73c0e7fc77b771febf4af44f340dff40001ffae0df5b5b5bf776e0001ff0e7baf5b40001ff658e8df61f70df16514f7c514f7c1655434f41414fc02df65677f11d10001ff17c1419cf03f4b0001ff13c1bd0df1fc7c7b1ec471240001ffcc56a0df16a0df17c543f7c543f7c1455434f41443f50f15b7df5ccd8f41cdf1560001ff17c1416fd47f13c16a0df1fc7c7b1ec47146f8bfdd56d54b6d34f4bf0f5c2fa0f2af6d4be1fbbf8df0fb4f6d4bf2f08fe2fd4fd1fc4f6d4bf2f35f260001ff4c51e3cfc57bfcc4f7bfc7b0e74c7745cdf3c3cfcc4adf7b515c7dfcc15c7df3cc4f3cfc7bee1df7c10001ff760e7abf0e71e3cfcfc7b7b653ca50df3ca50df65b1f68f4cb1f3cb1f65c2fa0f9b3ca50df68fb1f6d4fd1f53c34fa50df68fb1f21fc7f50f63ca50df6fb68f621fcc62d32f6 116))) (by decide +kernel)
def Zgt : List Zj := Zm Ze 256 11 [0x22804081c140c12,0xf004081c140c12]
set_option maxHeartbeats 0 in
lemma Zoc : Zd Zg Zgt := capStep Zkt (Zl 284 144 0 (Zb Zh 100 (unW 0x6636f63c6bd0e61bbdfc6b1f67b1e6acac1c1b1c66850001ff671e6dcfdd1bbdac1c660cf0e6ac0001ffe1f1b0cfbdac1c1d0001ffc10001ff0e647f0e63c6bd6a69df6613f4fc6b1f67b1e65bac1c5b4067df67747475b7660cf0e67af443b0001ff45b447 13))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZqO : List Zj := (Zgs ++ Zgt)
set_option maxRecDepth 16384 in
lemma ZqP : Zd Zg ZqO := (Za Zob Zoc)
def ZqQ : List Zj := [([0, 1, 2, 3, 4, 5].map xN, 10, 2)]
set_option maxHeartbeats 0 in
lemma ZqR : Zd Zg ZqQ := capStep ZqP (Zl 284 17 0 (Zb Zh 35 (unW 0xbbf2d53ca50df3ca50df68f5b1f68fb4fb1f3cb1ffd5c4ffdc2f3ca50df68fb1fa0f34f21f53cb4fa50df68fb1fdd5 6))) (by decide +kernel)
lemma ZqS : Zd Zg [([0, 1, 2, 3, 4, 5].map xN, 10, 2)] := ZqR

def T_raw : Nat := 508887990328557738
def wit : Circuit := ⟨[⟨.and, [1,5]⟩, ⟨.or, [4,0]⟩, ⟨.or, [7,6]⟩, ⟨.and, [2,5]⟩, ⟨.or, [2,6]⟩, ⟨.and, [0,3]⟩, ⟨.or, [11,9]⟩, ⟨.and, [10,4]⟩, ⟨.not, [13]⟩, ⟨.not, [12]⟩, ⟨.and, [14,5]⟩, ⟨.or, [15,16]⟩, ⟨.and, [17,8]⟩], 18⟩
lemma wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
lemma wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := Zkx wit_legal (by decide +kernel)
lemma upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
lemma lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact ZdF (T := T_raw) (Tp := stop_T) (V := 13) (Lf := 10) (p0 := 1) (p1 := 9) (p2 := 41) (p3 := 59) (by decide +kernel) (by decide +kernel) stop_B (by change ZN true stop_R stop_T 10; exact stop_L) (by decide) ZqS h hlt

end PEqualNP.Outside.V_meta_128864__k13_aux

theorem PEqualNP.Outside.V_meta_128864__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (508887990328557738 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (508887990328557738 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128864__k13_aux.upper, PEqualNP.Outside.V_meta_128864__k13_aux.lower⟩
