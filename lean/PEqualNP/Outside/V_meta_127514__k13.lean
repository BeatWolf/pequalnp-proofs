import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127514__k13_aux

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
def ZbV (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
lemma ZW {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
lemma Zjf {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (ZbV d) b a := by
  rcases ZW h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, ZbV, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
lemma ZnI {u d} (h : allowed u d) : allowed u (ZbV d) ∧ ZbV (ZbV d) = d := by
  rcases ZW h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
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
private lemma Zdh {u target k S} (h : ZS u target k S) : ∀ a ∈ S, proper a := by
  induction h using ZS.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma ZnJ {u target k S} (h : ZS u target k S) : S.card ≤ k + 1 := by
  induction h using ZS.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma Zan (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma Zay (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma Zah (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma Zap (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
lemma Zam {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
lemma Zbx (a : Sig) : nrm false a = a := rfl
lemma Zrr (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, Zah, Bool.not_true]
lemma ZnK {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
lemma Zjg (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
lemma Zkn (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, Zah, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, Zjg]
lemma ZbY {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
lemma Zkz {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact ZbY h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
lemma ZaL (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
lemma ZnL (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply Zam
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, ZaL, ha, hb, Zap, Zah, Bool.and_true, Bool.and_false,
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
def ZaE (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma Zjh (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Zam <;> intro i <;>
    simp only [Zap, Zan, Zay, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma ZoS : neg zero = one ∧ neg one = zero := by decide
private lemma Zcw {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma Zko {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := Zjh a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := Zjh b
  by_cases he : a = b
  · subst b
    left
    rcases ZW hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases Zcw ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases ZW hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases ZW hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases Zcw hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases ZW hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases ZW hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
lemma Zdi (a : Sig) : nrm true a ≠ one := by
  intro h
  have := Zrr a
  rw [h, Zay] at this
  exact Bool.noConfusion this
lemma Zhs {u w a b} (d : Bool) (ha : ZaE u w a) (hb : ZaE u w b) :
    ZaE u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := Zko (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold ZaE
    simp only [Zbx] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := ZnL d a b
    unfold ZaE
    rw [eq]
    exact Zko e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨Zdi a, Zdi b⟩)
lemma ZaN {u w} {v : Sig} (h : v = zero ∨ v = one) : ZaE u w v := by
  refine Or.inr fun hp => ?_
  have := Zkz hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma ZcK {u} (w : List Sig) (i : Nat) : ZaE u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact ZaN (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
lemma ZoT {w a} (h : ZaE true w a) : ZaE true w (neg a) := by
  unfold ZaE
  rwa [Zkn]
def ZM (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma ZoU (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ZM g = false) :
    ZaE u (w.map (nrm u)) (gv w g) ∨ (ZM g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : ZaE u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply Zam
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, ZaL, Zay, Bool.and_true]; simp only [ite_true, ZaL, Zan, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (ZaN (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (ZcK w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact Zhs d (ZcK w i) (ZcK w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact ZaN (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, ZoS]))
    | cons i l => exact ZoT (ZcK w i)
private lemma ZnM {u target} {w : List Sig} {z : Sig} {k S c} (h : ZS u target k S)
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
    · have hp := Zdh h z hm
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
private lemma ZnN (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (Zan _).symm
  | some a => rfl
private lemma Zrs (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, ZnN]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact Zay _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [ZaL]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact Zan _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [ZaL]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [Zah, Zan]
    | cons a l => exact Zah _ _
private lemma Zji (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, Zrs i g w (hg g (List.mem_cons_self ..))]
abbrev Zz (R : Type) := R → Bool
def inv {R} (a : Zz R) : Zz R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Zz R) : Zz R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Zz R) : Zz R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def ZC {R} (a : Zz R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Zz R) : Nat := by
  classical exact if ZC a then 1 else 0
noncomputable def mass {R} (xs : List (Zz R)) : Nat := (xs.map cost).sum
def Zo {R} (u : Bool) (pool : List (Zz R)) (v : Zz R) : Prop :=
  v ∈ pool ∨ ZC v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Zz R)) := ∀ a ∈ xs, Zo u pool a
def ZI {R} (u : Bool) (roots : List (Zz R)) : Nat → List (Zz R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Zz R)) (a b : Zz R), ZI u roots p bank ∧ Zo u bank a ∧
      Zo u bank b ∧ c = combine op a b :: bank
lemma ZI.start {R u} {roots : List (Zz R)} : ZI u roots 0 roots := rfl
lemma ZI.two {R u} {roots : List (Zz R)} {p bank a b} (op : Bool) (h : ZI u roots p bank)
    (ha : Zo u bank a) (hb : Zo u bank b) : ZI u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
lemma ZI.ind {R u} {roots : List (Zz R)} {motive : ∀ p bank, ZI u roots p bank → Prop}
    (start : motive 0 roots ZI.start)
    (two : ∀ {p bank a b} (op : Bool) (h : ZI u roots p bank) (ha : Zo u bank a)
      (hb : Zo u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (ZI.two op h ha hb))
    {p bank} (h : ZI u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Zz R) : Nat → List (Zz R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Zz R) (rest : List (Zz R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
lemma Run.stop {R u} {goal : Zz R} : Run u goal 0 [goal] := List.Perm.refl _
lemma Run.perm {R u} {goal : Zz R} {s : Nat} {xs zs : List (Zz R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
lemma Run.two {R u} {goal : Zz R} {s : Nat} {a b : Zz R} {rest : List (Zz R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
lemma Run.ind {R u} {goal : Zz R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
lemma Zbe {R} (a : Zz R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
lemma Zht {R} (a : Zz R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
lemma Zat {R} {a : Zz R} (h : ZC a) : ZC (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
lemma ZaJ {R} (a : Zz R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
lemma Zdt {R} (a : Zz R) : cost (inv a) = cost a := by
  have : ZC (inv a) ↔ ZC a := ⟨fun h => ZaJ a ▸ Zat h, Zat⟩
  by_cases h : ZC a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬ZC (inv a) from fun x => h (this.mp x), ite_false]
lemma ZaM {R u} {bank : List (Zz R)} {a} (hu : u = true) (h : Zo u bank a) : Zo u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (ZaJ a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (Zat h))
  · exact Or.inl h
lemma Zim {R} {a b : Zz R} (op) (h : ZC a) (g : ZC b) : ZC (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
lemma Zin {R u} (op) {a b : Zz R} {bank}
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
lemma Zaz {R u} {bank v} (w : Zz R) (h : Zo u bank v) : Zo u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
lemma ZkA {R u} (roots : List (Zz R)) {p bank a b} (op) (hp : ZI u roots p bank)
    (ha : Zo u bank a) (hb : Zo u bank b) :
    ∃ q next, ZI u roots q next ∧ Zo u next (combine op a b) ∧
      (∀ v, Zo u bank v → Zo u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : ZC a ∨ ZC b
  · refine ⟨p, bank, hp, Zin op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : ZC a <;> by_cases cb : ZC b
    · simp only [cost, ca, cb, Zim op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬ZC a := fun h => c (Or.inl h)
    have cb : ¬ZC b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, ZI.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => Zaz _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
lemma ZdE {R u} {bank : List (Zz R)} {d a b} (hd : allowed u d) (ha : Zo u bank a) (hb : Zo u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Zo u bank x ∧ Zo u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases ZW hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, ZaM hu hb, rfl, Zdt b⟩
  · exact ⟨false, inv a, b, rfl, ZaM hu ha, hb, Zdt a, rfl⟩
lemma Zdj {R u} (roots : List (Zz R)) {p bank a b} (d) (hd : allowed u d) (hp : ZI u roots p bank)
    (ha : Zo u bank a) (hb : Zo u bank b) :
    ∃ q next, ZI u roots q next ∧ Zo u next (comb d a b) ∧
      (∀ v, Zo u bank v → Zo u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := ZdE hd ha hb
  rw [e, ← cx, ← cy]
  exact ZkA roots op hp hx hy
lemma Zau {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
lemma contraction {R u} {goal : Zz R} (nc : ¬ZC goal) {s ws}
    (h : Run u goal s ws) (roots : List (Zz R)) {p bank}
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
    obtain ⟨r, T, hT, hz, inc, le⟩ := Zdj roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases Zau hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Zau hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := Zht a (kept kb b rest) ka
    have hlen' := Zht b rest kb
    rw [Zbe] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [Zbe, Zbe]
    omega
def observe (a : Sig) : Zz Row := fun r => bit r a
def table (f : Zz Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
lemma Zav (f : Zz Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
lemma Zbh (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact Zav (observe v) ⟨j, hj⟩
lemma Zio (f : Zz Row) : observe (table f) = f := by funext r; exact Zav f r
lemma Zkp (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact Zah _ _
lemma Zgv (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, Zap, comb]; split_ifs <;> rfl
lemma ZbZ {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
lemma ZaA {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
lemma ZaK (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma ZaF (a b : Sig) (U : Finset Sig) :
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
lemma ZoV {u} {T : Sig} {k S} (h : ZS u T k S) (v : List Sig)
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
    have bm := ZaA kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := ZaA ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [ZaK, ZaK, er]
      exact ZaF a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, ZbZ, ZbZ, Zgv] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
lemma ZnO (f : Zz Row) : table (inv f) = neg (table f) := by
  rw [← Zbh (neg (table f)), Zkp, Zio]
lemma Zkc (d : Bool) (f g : Zz Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply Zam; intro r; rw [Zav, ZaL, Zav, Zav]; cases d <;> rfl
lemma Zbi {u} {bank : List (Zz Row)} {a} (h : Zo u bank a) :
    ZaE u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply ZaN
    cases b
    · exact Or.inl (Zam fun i => (Zav _ i).trans (Zan i).symm)
    · exact Or.inr (Zam fun i => (Zav _ i).trans (Zay i).symm)
  · have := ZnO a
    refine Or.inl ?_
    rw [← Zkn, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
lemma Zgw {u} {roots : List (Zz Row)} {p bank}
    (h : ZI u roots p bank) {T k S} (run : ZS u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ ZS u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using ZI.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, Zkc] at sub
    have rep := Zhs d (Zbi ha) (Zbi hb)
    obtain ⟨k', S', hk, run', sub'⟩ := ZnM (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def Zab (a : Sig) : Bool := !(bit 0 a)
lemma Zrt {u} {w : List Sig} (h : w.all Zab = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact ZnK (by have hw := List.all_eq_true.mp h a ha; simp only [Zab, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
lemma ZkB {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : Zab T = true) (nR : roots.all Zab = true)
    (h : ZI u (roots.map observe) p bank) (hit : Zo u bank (observe T)) :
    ∃ k S, k ≤ p ∧ ZS u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := Zbi hit
  rw [Zbh] at hm
  unfold ZaE at hm
  rw [ZnK (by simp only [Zab, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := Zgw h (ZS.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, Zbh, List.map_id']
  rw [e, Zrt nR] at hs
  exact hs
lemma ZaT {u T k S} (h : ZS u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using ZS.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [Zap, Zap, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
lemma Zjj {u T k S} (h : ZS u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := ZaT h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
lemma Zcx {u T k S} (h : ZS u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using ZS.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [Zap] at hp hn
      subst none
      rcases ZW hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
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
def Zqr (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, ZI u (roots.map observe) p bank → Zo u bank (observe T) → L ≤ p
def ZF (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬ZS u T k S
def Zcz (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
lemma Zdu {u roots T L} (hp : proper T) (nT : Zab T = true) (nR : roots.all Zab = true)
    (essential : ∀ a ∈ roots, Zcz T roots a)
    (noRun : ZF u T L roots.toFinset) : Zqr u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := ZkB hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact Zjj run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
lemma ZaU {v : Sig} (hv : proper v) : ¬ZC (observe v) := by
  rintro ⟨b, h⟩
  have hr : ZaE false [] v := by
    apply ZaN
    cases b
    · exact Or.inl (Zam fun i => (congrFun h i).trans (Zan i).symm)
    · exact Or.inr (Zam fun i => (congrFun h i).trans (Zay i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
lemma ZnP (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
lemma ZkC (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def ZcA (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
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
lemma Zak (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
lemma ZaO (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
lemma nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
lemma ZaG (w p : Nat) : ZcA w (Nat.pow 2 p) = w.testBit p := by
  unfold ZcA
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
lemma Zgx (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply Zam; intro r; rw [Zap, ZG, ZG, ZG]
  by_cases h0 : o = 0
  · subst h0; exact ZP a b _
  by_cases h1 : o = 1
  · subst h1; exact Zak a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [ZaO, ZP]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [ZaO, ZP]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
lemma ZoW (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
lemma ZnQ : W full = one := by
  apply Zam; intro r; rw [ZG, Zay]; revert r; decide +kernel
lemma ZcL {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def Zae (R : List Nat) : List Sig := R.map fun i => W (xN i)
def ZN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Zqr u (Zae R) (W T) L
def Zw (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (Zae R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev Zym (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ Zab (W T) = true ∧ (Zae R).Nodup ∧ (Zae R).all Zab = true ∧
  (∀ a ∈ Zae R, Zcz (W T) (Zae R) a) ∧ proper (W T)
lemma Zby {T R E} (h : Zw T R E = true) : Zym T R := by
  simp only [Zw, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ Zae R, Zcz (W T) (Zae R) a := by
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
  · have : bit 0 (W T) = false := (ZG 0 T).trans h0; simp only [Zab, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (ZG 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [Zab, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, Zan, Zan] at hd; exact hd rfl
      · intro hh; rw [hh, Zay, Zay] at hd; exact hd rfl
lemma Zyn {u T R E K} (hB : Zw T R E = true) (h : ZF u (W T) K (Zae R).toFinset) :
    ZN u R T (K + 1) := by
  have b := Zby hB
  exact Zdu b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
lemma Zbl : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def Zai (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
lemma Zbf {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
lemma ZnR {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (Zai ws a b d ka kb).length ≤ cap →
      ZF u T (cap - 1) (Zai ws a b d ka kb).toFinset) :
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
    have hz := Zdh tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, Zbf (hn.erase _) b, Zbf hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [ZaK, ZaK, er, he, her]
      exact ZaF a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := ZaA kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (Zai ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, ZaA ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (Zai ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := ZnJ tail
    have len : (Zai ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def Zca (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def ZZ (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def ZR (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def ZY (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
lemma Zcb (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((ZY rest a b z ka kb).map W).toFinset = (ZZ rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [ZY, ZZ, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
lemma ZdF (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (ZY rest a b z ka kb).length = (ZZ rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [ZY, ZZ, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
lemma ZkD {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ ZY rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [ZY, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
lemma Zhu {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (ZZ rest a b z ka kb).Nodup) :
    ((ZY rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((ZY rest a b z ka kb).map W).toFinset.card = (ZZ rest a b z ka kb).length := by
    rw [Zcb, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, ZdF]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
lemma Zbs : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (Zbs h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
lemma Zjk {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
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
lemma Zhv {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := Zjk h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => ZcL (h2 x hx) (h2 y hy) e⟩
def Zr (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, ZF u (W T) k (s.map W).toFinset
lemma Zp (u T k) : Zr u T k [] := fun _ h => by cases h
private lemma Zaq {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || ZR z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || ZR z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact ZnQ))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
lemma Zs {u R T E K W'} (hB : Zw T R E = true) (hI : Zr u T K W')
    (h : W'.contains (R.map xN) = true) : ZN u R T (K + 1) := by
  apply Zyn hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [Zae, List.map_map, Function.comp_def] using this
def Zn {R S : Type} (rows : S → R) (a : Zz R) : Zz S := fun r => a (rows r)
lemma Zip {R S : Type} (rows : S → R) (k : Bool) (a : Zz R) (ws) :
    (kept k a ws).map (Zn rows) = kept k (Zn rows a) (ws.map (Zn rows)) := by cases k <;> rfl
lemma Zbj {R S : Type} (rows : S → R) (d) (a b : Zz R) :
    Zn rows (comb d a b) = comb d (Zn rows a) (Zn rows b) := by unfold comb; split_ifs <;> rfl
lemma Zjl {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (Zn rows goal) s (ws.map (Zn rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, Zip, Zbj] at ih ⊢; exact Run.two op hd ka kb ih
lemma ZdG {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬ZC (Zn rows goal)) {roots : List (Zz S)} {p bank L}
    (hp : ZI u roots p bank) (hs : supply u bank (ws.map (Zn rows)))
    (hl : ∀ q bs, ZI u roots q bs → Zo u bs (Zn rows goal) → L ≤ q) :
    L + mass (ws.map (Zn rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (Zjl rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev ZA := Nat × Nat × List Nat × Bool
def Zc (u : Bool) (R : List Nat) (T : Nat) (s : ZA) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ Zae R, Zo u (roots.map observe) (Zn f (observe a))) ∧
    ¬ZC (Zn f (observe (W T))) ∧
    ∀ p bank, ZI u (roots.map observe) p bank → Zo u bank (Zn f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def ZdH : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && ZdH xs
lemma ZnS {l : List Nat} (h : ZdH l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [ZdH, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def Zbm : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => Zbm vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
lemma Zcc (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
lemma ZoX (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    Zbm vs w r < 64 := by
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
lemma Zbt (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (Zbm vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [Zbm, ih _ _ hni, Zak, Zcc, decide_eq_false hne, Bool.and_false, Bool.or_false]
lemma Zjm (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (Zbm vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [Zbm, List.getElem_cons_zero]
      rw [Zbt vs _ _ v hv_not, Zak, Zcc, hw v (List.mem_cons_self ..), ZkC, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [Zbm, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [Zak, Zcc, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def Zjn (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  ZdH vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := Zbm vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
lemma Zk {u R T E R' E' G d L vs w flip} (_hB : Zw T R E = true) (hB' : Zw G R' E' = true)
    (hL : ZN u R' G L) (h : Zjn u R T R' G d vs w flip = true) : Zc u R T (d, L, vs, flip) := by
  have b' := Zby hB'
  simp only [Zjn, ZnP, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := ZnS hnd
  let f : Row → Row := fun r => ⟨Zbm vs w r.val, ZoX vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := ZG _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ Zae R, Zo u ((Zae R').map observe) (Zn f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : Zn f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, ZG, Zbl ⟨vs[j], hi6⟩ (f r), Zbl ⟨j, hj6⟩ r]
        exact Zjm vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : Zn f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, Zbl ⟨i, hi6⟩ (f r)]
        exact Zbt vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, Zae R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : Zn f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, ZG]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact ZaU b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : Zn f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, ZG]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => ZaU b'.2.2.2.2.2 (by rw [← ZaJ (observe (W G))]; exact Zat hc)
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
      have ha' := ZaM hu ha
      rw [ZaJ] at ha'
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
def Zjo (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => Zjo u (bif Zca u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def Zjp (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Zz Row := Zn f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Zz Row)) (P : List Nat) : Prop := ∀ v ∈ P, Zo u bank (RF f v)
lemma Zbu (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := ZG _ _
lemma Zgy {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [ZG] at h; rw [Zbu, Zbu]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
lemma Zgz {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [Zbu]; exact Nat.zero_testBit _
lemma ZnT {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
lemma Zvg {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [ZG] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [Zbu, Zbu]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
lemma ZkE {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : ZC (RF f v) := by
      rw [← Zgy dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, Zgz]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, ZnT dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
lemma Zyo {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Zo u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← Zgy dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, Zgz]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, ZnT dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, Zvg dom] at e
    have e' := ZaM hu e; rwa [ZaJ] at e'
lemma ZnU {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : Zca u o = true) (hr : ZI u roots p bank) (hP : PS u f bank P)
    (ha : Zo u bank (RF f a)) (hb : Zo u bank (RF f b)) :
    ∃ next, ZI u roots (p + 1) next ∧ PS u f next P ∧ Zo u next (RF f (nb o a b)) ∧ ∀ v, Zo u bank v → Zo u next v := by
  obtain ⟨e, he, heq⟩ := ZoW u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [Zgx, heq, Zgv, Zbj]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := ZdE (d := e) he ha hb
  refine ⟨_, ZI.two op hr hx hy, fun v hv => Zaz _ (hP v hv), ?_, fun v hv => Zaz _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
lemma Zkq {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Zo u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, Zgz⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
lemma ZnV {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : ZI u roots p bank)
    (hP : PS u f bank P) : ∃ next, ZI u roots (p + cs.length) next ∧ PS u f next (Zjo u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, ZI u roots (p + 1) next ∧ PS u f next (bif Zca u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : Zca u c.1
      · refine ⟨_, ZI.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => Zaz _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := ZnU c.1 _ _ ho hr hP (Zkq hP c.2.1) (Zkq hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev Zac := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def ZaB (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then ZaB u d P vs (Nat.add acc 1)
    else if avD u d P m then ZaB u d P vs acc
    else none
def Zbz (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def ZgA (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : Zac) : Bool :=
  match ZaB u c.1 c.2.2.2 rest 0 with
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
lemma Zbv {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Zo u bank (RF f v) :=
  Zyo dom hP (by simpa only [av, avD] using h)
lemma Zbn {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), ZaB u d P l acc = some s0 →
      (∀ v ∈ l, Zo u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [ZaB, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold ZaB at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := Zbn dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact Zbv dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := Zbn dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Zbv dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
lemma Zkr {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, Zbe]; exact Nat.add_le_add (ZkE dom v) ih
lemma Zhw {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Zz Row)) :
    Zbz d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [Zbz, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (ZkE dom a) _
lemma Zks (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((ZZ rest a b z ka kb).map observe).map (Zn f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [ZZ, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def Zcd (u : Bool) (_R : List Nat) (T : Nat) (c : Zac) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Zz Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬ZC (Zn f (observe (W T))) ∧ ZI u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, ZI u (roots.map observe) p bank → Zo u bank (Zn f (observe (W T))) → c.2.1 ≤ p
lemma ZnW {u R T c k rest a b o ka kb} (hc : Zcd u R T c) (ho : Zca u o = true)
    (nd : (ZZ rest a b (nb o a b) ka kb).Nodup)
    (h : ZgA u k rest a b (nb o a b) ka kb c = true) :
    ZF u (W T) k (ZZ rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold ZgA at h
  cases hr0 : ZaB u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := Zbn dom hP rest 0 s0 hr0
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
        (sumc c.1 rest + cn c.1 (nb o a b)) + (Zbz c.1 ka a + Zbz c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = Zbz c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = Zbz c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', ZI u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Zo u bank' (RF f (nb o a b)) ∧
        (∀ v, Zo u bank v → Zo u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (Zbz c.1 ka a + Zbz c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := ZnU o a b ho hr hP (Zbv dom hP ha') (Zbv dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, Zbv dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((ZZ rest a b (nb o a b) ka kb).map observe).map (Zn f)) := by
      rw [Zks]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Zo u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact Zbv dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact Zbv dom r2 (hka rfl)
        · exact kb' v hv
    have bound := ZdG f (ZoV run _ nd rfl) nc r1 supp lo
    rw [Zks, Zbe] at bound
    have m1 := Zhw dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := Zhw dom kb b (rest.map (RF f))
    have m3 := Zkr dom rest
    have m4 := ZkE dom (nb o a b)
    omega
def ZK (u : Bool) (Z : List ZA) (c : Nat × List (Nat × Nat × Nat)) : Zac :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, Zjo u (Zjp s.1 s.2.2.1) c.2)
lemma Zt {u R T} {Z : List ZA} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, Zc u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (ZK u Z), Zcd u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (Zjp (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [Zgy dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := ZnV q.2 (ZI.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [ZK, Nat.zero_add] using b1, b2, lo⟩
def Zba (_l : List Nat) (v : Nat) : Nat := v
lemma ZnX : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (Zba l a) = W (Zba l b) → W a = W b := by
  intro l hl a b h
  exact h
def Ziq (_T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && l.isEmpty
lemma ZkF {u T k} (l : List Nat) (hT : Ziq T l = true) (s : List Nat)
    (h : ZF u (W T) k ((s.map (Zba l)).map W).toFinset) : ZF u (W T) k (s.map W).toFinset := by
  rw [show (s.map (Zba l)) = s from List.map_id s] at h
  exact h
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Empty
abbrev KwM := Empty
def Zx (q : KwD) : KwM := q
def ZkG (_T : Nat) (_q : KwD) : Bool := false
def ZnY (_l : List Nat) (_q : KwM) : Bool := false
lemma ZoY {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : ZkG T q = true) (h : ZnY l (Zx q) = true) : ZF false (W T) k (l.map W).toFinset := by
  cases q
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
lemma Zcy (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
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
lemma ZgB (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := Zcy (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
lemma Zbb {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
lemma ZaH (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := ZgB b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
lemma Zdk {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
lemma Zjq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [ZP, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
lemma Zdl {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← Zjq hv]
  rw [ZaH, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
lemma ZaV {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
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
lemma ZcB (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (ZT N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [ZT, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := ZcB N m x hx
    change x * (1 + ZT N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (ZT N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * ZT N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + ZT N m * x * 2 ^ N < 2 ^ N + ZT N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = ZT N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * ZT N m + 1) * 2 ^ N := by rw [Nat.mul_comm (ZT N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
lemma ZcC (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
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
      exact ZcC N m x hx i' j (by omega) hj
def Zaf (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif ZcA w m then blkM else 0) (Nat.mul (Zaf blkM pow2N w ms) pow2N)
lemma Zjr (N w : Nat) : ∀ P : List Nat,
    Zaf (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, Zaf, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := Zjr N w ps
    simp only [List.map_cons, Zaf, List.length_cons, Nat.succ_mul, ZaG]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change Zaf (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
lemma Zjs (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (Zaf (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, Zaf, Zak, ZaG]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (Zaf (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (Zaf (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show Zaf (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          Zaf (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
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
      change (Zaf (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show Zaf (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        Zaf (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact Zjs N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def ZO (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif ZcA w m then 1 else 0) (Nat.mul (ZO w ms) 2)
lemma ZbU (w : Nat) : ∀ Q : List Nat, ZO w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, ZO, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := ZbU w qs
    simp only [List.map_cons, ZO, List.length_cons, Nat.pow_succ, ZaG]
    change ((bif w.testBit q then 1 else 0) ||| (ZO w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
lemma Zdm (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (ZO w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, ZO, Zak, ZaG]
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
      exact Zdm w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
lemma ZgC {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    ZF uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := ZaV hlt hne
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
  · obtain ⟨v, hv, hvp, hvq⟩ := Zcx run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [ZG]; exact hpi.2) (by rw [ZG]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [ZG] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := ZaT run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [ZG, ZG, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [ZG, ZG]; exact hw0 x hx
def Zce : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: Zce 15 [x] xs
  | n + 1, acc, x :: xs => Zce n (x :: acc) xs
def Zf (l : List α) : List (List α) := Zce 16 [] l
lemma ZnZ {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ Zce k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold Zce at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold Zce at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold Zce at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
lemma Zoa {l b : List α} {x : α} (hb : b ∈ Zf l) (hx : x ∈ b) : x ∈ l := by
  rcases ZnZ hb hx with h | h
  · cases h
  · exact h
def Zbo (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
lemma ZcD {l : List α} {i : Nat} {x : α} (h : Zbo (Zf l) i = some x) : x ∈ l := by
  unfold Zbo at h
  cases hb : nth (Zf l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact Zoa (Zbs hb) (Zbs h)
abbrev ZH := List Zac × List KwD × List (List Nat) × List Nat × List Nat
def ZH.cuts (t : ZH) : List Zac := t.1
def ZH.kws (t : ZH) : List KwD := t.2.1
def ZH.perms (t : ZH) : List (List Nat) := t.2.2.1
def ZH.mts (t : ZH) : List Nat := t.2.2.2.1
def ZH.xts (t : ZH) : List Nat := t.2.2.2.2
def ZdI (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List Zac)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match Zbo cuts i with
    | some c => ZgA u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match Zbo kwms (Nat.sub i n0) with
      | some q => ZnY (ZY rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), Zbo nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := ZY rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => ZR w s) else kd.all (fun w => ZR (Zba l w) s))
    | _, _ => false
def ZQ : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match ZQ ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def Zbp (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List Zac)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if ZdI u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def ZX (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List Zac)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match Zbp u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match Zbp u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match Zbp u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  Zbp u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def Zaw (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List Zac)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || ZR z0 s then some hs
      else ZX true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || ZR z1 s then some hs1
      else ZX true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || ZR z2 s then some hs2
      else ZX true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || ZR z3 s then some hs3
    else ZX true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || ZR z0 s then some hs
      else ZX false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || ZR z1 s then some hs1
    else ZX false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def Zdv (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List Zac)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match Zaw u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => Zdv u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def ZgD (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List Zac)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match Zdv u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => ZgD u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def Zvh (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := Zaf blkM pow2N w PM
  let vw := Nat.mul (ZO w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def ZkH (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List Zac)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(ZR T s)) then none
  else
    let winfo := s.map (Zvh u blkM pow2N repM allM PM QM)
    ZgD u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (ZQ winfo) 0 hs
def ZbA (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List Zac)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match ZkH u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => ZbA u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev ZD (u : Bool) (R : List Nat) (T : Nat) (t : ZH) : Prop :=
  (∀ c ∈ t.cuts, Zcd u R T c) ∧ t.kws.all (ZkG T) = true ∧ t.perms.all (Ziq T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def ZdJ (T : Nat) (t : ZH) : Bool :=
  t.kws.all (ZkG T) && t.perms.all (Ziq T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
lemma Zy {u R T t} (hc : ∀ c ∈ t.cuts, Zcd u R T c) (h : ZdJ T t = true) : ZD u R T t := by
  simp only [ZdJ, ZnP, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
lemma ZkI {u R T t k next o rest a b ja jb i} (ht : ZD u R T t)
    (hn : ∀ s ∈ next, ZF u (W T) k (s.map W).toFinset)
    (ho4 : Zca u o = true) (nk : (ZZ rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ ZY rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : ZdI u k t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zx)) t.perms (Zf next) rest a b (nb o a b) ja jb i = true) :
    ZF u (W T) k (ZZ rest a b (nb o a b) ja jb).toFinset := by
  unfold ZdI at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : Zbo (Zf next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ ZY rest a b (nb o a b) ja jb, ZR (Zba l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (Zbs hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [Ziq, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← Zcb]
          apply ZkF l hsym
          have hsub : (((ZY rest a b (nb o a b) ja jb).map (Zba l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((ZY rest a b (nb o a b) ja jb).map (Zba l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (Zba l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, ZnX l hlt5 he⟩
            exact hgen _ (Zhu nk)
          have hcard : (s.map W).toFinset.card ≤ (((ZY rest a b (nb o a b) ja jb).map (Zba l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (ZcD hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : Zbo (Zf (t.kws.map Zx)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← Zcb]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (ZcD hg)
          have hqok : ZkG T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (ZY rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [ZdF]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [ZZ, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact ZoY (Zhu nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : Zbo (Zf t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact ZnW (ht.1 q (ZcD hg)) ho4 nk hi
def ZaP (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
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
lemma ZdK (u : Bool) (P Q : List Nat) : ZL u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
lemma ZU {u P Q m1 m2 l1 l2} (h1 : ZL u P Q m1 l1) (h2 : ZL u P Q m2 l2) :
    ZL u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [Zak, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
lemma Zax {u P Q x} (hx : ZaP u P Q x) : ZL u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
lemma Zru (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (ZO w (Q.map (Nat.pow 2))) (ZT Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    ZaP u P Q (w, Zaf (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (Zaf (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (Zaf (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := Zaf (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (ZO w (Q.map (Nat.pow 2))) (ZT N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := Zjr N w P
  have hvw : vw < 2 ^ (M * N) := ZcB N M (ZO w (Q.map (Nat.pow 2))) (ZbU w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact Zdk
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := Zjs N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [ZcC N M (ZO w (Q.map (Nat.pow 2))) (ZbU w Q) i j hi hj, Zdm w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, Zdl hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, ZP, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, ZaO, etu, etv']
    simp only [↓reduceIte]
lemma Zhx (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, ZaP u P Q x) →
    ZL u P Q ((ZQ ws).headD 0) (ws.map Prod.fst)
  | [], _ => ZdK u P Q
  | x :: xs, hxs => by
    have ih := Zhx u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := Zax (hxs x (List.mem_cons_self ..))
    unfold ZQ
    cases hs : ZQ xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [Zak, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact ZU hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using ZU hx ih
lemma ZdL {u : Bool} {P Q : List Nat} {z kz : Nat}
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
lemma ZdM {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    ZL u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ Zdk
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [ZP, Zdl hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [ZaO, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
lemma Zar (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (ZZ rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [ZZ, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
lemma Zcf {u : Bool} {R : List Nat} {T0 : Nat} {t : ZH} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : ZD u R T0 t) (hn : ∀ sx ∈ next, ZF u (W T0) k (sx.map W).toFinset)
    (ho4 : Zca u o = true) (nk : (ZZ (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ ZY (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : ZL u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (ZZ (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : Zbp u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zx)) t.perms (Zf next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    ZF u (W T0) k (ZZ (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold Zbp at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : ZdI u k t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zx)) t.perms (Zf next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact ZkI ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact ZgC ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
lemma Zjt {u : Bool} {R : List Nat} {T0 : Nat} {t : ZH} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : ZD u R T0 t) (hn : ∀ sx ∈ next, ZF u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : ZL u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : ZL u t.mts t.xts kaM [a]) (hkb : ZL u t.mts t.xts kbM [b])
    (hkz : ZL u t.mts t.xts kz [nb o a b])
    (hchk : ZX u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zx)) t.perms (Zf next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    ZF u (W T0) k (ZZ (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : Zca u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [Zca, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (ZZ (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := ZaA jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, ZaA ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases Zau hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases Zau h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ ZY (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases ZkD hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold ZX at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := Zf t.cuts
  set kwms := Zf (t.kws.map Zx)
  set nx := Zf next
  set m0 := Nat.lor kRest kz
  cases h1 : Zbp u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : Zbp u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : Zbp u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact Zcf ht hn opk nk sub rlen_eq hfit (ZU hkR hkz) (Zar (prefWs ++ bsWs) a b z false false) hchk
        · exact Zcf ht hn opk nk sub rlen_eq hfit (by have h := ZU (ZU hkR hkz) hkb; rwa [List.append_assoc] at h) (Zar (prefWs ++ bsWs) a b z false true) h3
        · exact Zcf ht hn opk nk sub rlen_eq hfit (by have h := ZU (ZU hkR hkz) hka; rwa [List.append_assoc] at h) (Zar (prefWs ++ bsWs) a b z true false) h2
        · exact Zcf ht hn opk nk sub rlen_eq hfit (by have h := ZU (ZU hkR hkz) (ZU hka hkb); rwa [List.append_assoc] at h) (Zar (prefWs ++ bsWs) a b z true true) h1
lemma Zkd {u : Bool} {R : List Nat} {T : Nat} {t : ZH} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : ZD u R T t) (hn : ∀ sx ∈ next, ZF u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : ZaP u t.mts t.xts (a, ua, va, kaM)) (hb : ZaP u t.mts t.xts (b, ub, vb, kbM))
    (hkR : ZL u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : Zaw u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zx)) t.perms (Zf next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    ZF u (W T) k (ZZ (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    Zjt ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (Zax ha) (Zax hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold Zaw at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZR (Nat.land a b) s then some hs
        else ZX false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zx)) t.perms (Zf next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := Zaq hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZR (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := ZdL (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [ZP, ZP, Zak, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [ZP, ZP]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := Zaq hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZR (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := ZdL (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [ZP, Zak, ZP, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [Zak, Zak]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZR (Nat.land a b) s then some hs
        else ZX true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zx)) t.perms (Zf next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZR (Nat.lor a b) s then some hs1
          else ZX true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zx)) t.perms (Zf next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || ZR (Nat.xor a (Nat.land a b)) s then some hs2
            else ZX true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zx)) t.perms (Zf next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := Zaq hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZR (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := ZdM (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [ZP, ZP]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := Zaq hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZR (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := ZdM (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [Zak, Zak]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := Zaq hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || ZR (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := ZdM (u := true) (z := nb 2 a b) (@Zbb ua ub _ ha.1) (@Zbb va vb _ ha.2.1) (fun i j hi hj => by
              rw [ZaH, ZaH, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [ZaO, ZP, ZaO, ZP]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := Zaq hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || ZR (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := ZdM (u := true) (z := nb 3 a b) (@Zbb ub ua _ hb.1) (@Zbb vb va _ hb.2.1) (fun i j hi hj => by
              rw [ZaH, ZaH, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [ZaO, ZP, ZaO, ZP]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
lemma Zkt {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List Zac)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, ZaP u P Q x) → ZL u P Q prefK prefWs →
    Zdv u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (ZQ ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      ZL u P Q kRest (pW ++ bW) ∧
      Zaw u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : ZaP u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, ZaP u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := Zhx u P Q tl htl
      unfold Zdv at hgo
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
        have hkR := ZU hkP hsf_cov
        cases hpk_eq : Zaw u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : ZL u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := ZU (Zax hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : Zdv u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (ZQ tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
lemma Zrv {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List Zac)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, ZaP u P Q x) → ZL u P Q prefK prefWs →
    ZgD u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (ZQ ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        ZL u P Q kRest (pW ++ bW) ∧
        Zaw u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        ZL u P Q kRest (pW ++ bW) ∧
        Zaw u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : ZaP u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, ZaP u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold ZgD at hgo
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
        cases hbk0 : Zdv u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : Zdv u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (ZQ tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := Zkt tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := Zkt tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : ZL u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := ZU (Zax hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : ZgD u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (ZQ tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
lemma Zvi {u R T E t k next s hs hs_out} (hB : Zw T R E = true) (ht : ZD u R T t)
    (hn : ∀ sx ∈ next, ZF u (W T) k (sx.map W).toFinset)
    (h : ZkH u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZT t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (Zf t.cuts) (Zf (t.kws.map Zx)) t.perms (Zf next) s hs = some hs_out) :
    ZF u (W T) (k + 1) (s.map W).toFinset := by
  have b := Zby hB
  unfold ZkH at h
  dsimp only at h
  cases hpre : asc s && !(ZR T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := Zhv ha
    have lt := (Zjk ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := ZcL (lt x hx) b.1 e; subst this
      have : ZR x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (Zvh u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (ZT t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, ZaP u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact Zru u t.mts t.xts (lt w hw)
    apply ZnR ndW hTm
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
    have hgo' : ZgD u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zx)) t.perms (Zf next)
        s [] winfo s (ZQ winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := Zrv winfo s [] 0 hs hs_out hfst.symm hwinfo (ZdK u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        ZaP u t.mts t.xts (p1, u1, v1, k1) → ZaP u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        ZL u t.mts t.xts kRest (pW ++ bW) →
        Zaw u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zx)) t.perms (Zf next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        ZF u (W T) k (ZZ (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact Zkd ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold Zai at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (Zgx d a c) fits
      have e : (Zai (s.map W) (W a) (W c) d ka kb).toFinset = (ZZ (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold Zai ZZ; rw [Zgx]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold Zai at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := ZnI hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [Zgx]; exact (Zjf hd _ _).symm) fits
      have e : (Zai (s.map W) (W a) (W c) d ka kb).toFinset = (ZZ (pW ++ bW) c a (nb (ZbV d) c a) kb ka).toFinset := by
        unfold Zai ZZ; rw [Zgx, Zjf hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
lemma ZcE {u R T E t k next} (hB : Zw T R E = true) (ht : ZD u R T t)
    (hn : ∀ sx ∈ next, ZF u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    ZbA u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZT t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (Zf t.cuts) (Zf (t.kws.map Zx)) t.perms (Zf next) Ws hs = true →
    Zr u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold ZbA at hl
    cases h1 : ZkH u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZT t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (Zf t.cuts) (Zf (t.kws.map Zx)) t.perms (Zf next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact Zvi hB ht hn h1
      · exact ZcE hB ht hn ss hs' hl st hst
def Zob (t : ZH) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (ZT t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def ZB (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : ZH)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List Zac)) (kwms : List (List KwM)) : Prop :=
  Zw T R E = true ∧ ZD u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = ZT t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = Zf t.cuts ∧ kwms = Zf (t.kws.map Zx)
lemma Zv {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : Zw T R E = true) (ht : ZD u R T t)
    (hc : Zob t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    ZB u R T E t n0 n1 blkM M N pow2N repM allM PM QM (Zf t.cuts) (Zf (t.kws.map Zx)) := by
  simp only [Zob, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
lemma Zi {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : ZB u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : Zr u T k next) (hnl : nl = next.length) (hnx : nx = Zf next)
    (h : ZbA u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    Zr u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact ZcE hB ht hI Wpart hs h
def ZdN (cs : List (List Nat)) (i : Nat) : Nat :=
  match Zbo cs i with | some v => v | none => 0
def Zju : List Nat → List Nat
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
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: Zju ws
def ZgE (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => ZgE v n (v :: acc)
def Zbq (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := ZdN pal b
      Zbq pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := ZdN pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        Zbq pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            Zbq pal prev n rest2 (ZgE prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else Zbq pal prev n rest (ZgE prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := ZdN pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            Zbq pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            Zbq pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            Zbq pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            Zbq pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def Zb (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  Zbq pal 0 tokens (Zju ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def ZV : List Sig := Zae [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (ZV.getD i.val zero)
lemma Zrw : List.ofFn (fun i : Fin 6 => ZV.getD i.val zero) = ZV := rfl
lemma sampled (r : Row) : List.ofFn (sample r) = ZV.map (bit r) := by rw [← Zrw, List.map_ofFn]; rfl
lemma Zoc : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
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
lemma Zhy (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (ZG r (xN 0)).trans (Zbl 0 r)
  | ⟨1, _⟩ => exact (ZG r (xN 1)).trans (Zbl 1 r)
  | ⟨2, _⟩ => exact (ZG r (xN 2)).trans (Zbl 2 r)
  | ⟨3, _⟩ => exact (ZG r (xN 3)).trans (Zbl 3 r)
  | ⟨4, _⟩ => exact (ZG r (xN 4)).trans (Zbl 4 r)
  | ⟨5, _⟩ => exact (ZG r (xN 5)).trans (Zbl 5 r)
lemma Zod (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (Zhy r)
  rw [he]; exact Zoc r
lemma Zjv (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [ZG]; simp only [fOf, Zod]
lemma Zku (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates ZV).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← ZnN, Zji _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def Zir (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
lemma Zjw (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (Zir b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [Zhy]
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
lemma Zke (x : Fin 6 → Bool) :
    sample (Zir (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [Zjw]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
lemma Zkf {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates ZV).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates ZV).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← Zke x]
  change (C.wires (List.ofFn (sample (Zir (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← Zku C h C.output (Zir (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', Zjv]
lemma Zoe (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
lemma ZaC (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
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
      exact Zoe g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma ZaW (gs : List Gate)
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
private lemma ZdO (gs : List Gate) (h : gs.countP ZM = 1) :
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
private lemma ZbB (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma ZbC (p q : Nat) (hle : p &&& q = p) :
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
private lemma ZdP {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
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
private lemma Zbk (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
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
private lemma Zjx (gs : List Gate) :
    gs.countP ZM + gs.countP (fun q => !ZM q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases ZM g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def ZkJ (T p0 p1 p2 p3 : Nat) : Bool :=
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
        rw [Zap, Zap, ea, eb]
      · exact ⟨a, Finset.mem_insert_self _ _, ea⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv), hne⟩
  · intro k m U a _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · refine ⟨a, Finset.mem_insert_self _ _, fun e => hne ?_⟩
      rw [Zah, Zah, e]
    · exact ⟨v, Finset.mem_insert_of_mem hv, hne⟩
def LeS (S : Finset Sig) (r s : Row) : Prop := ∀ e ∈ S, bit r e = true → bit s e = true
lemma ZcM {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2) {r s : Row}
    (h : LeS (insert a (insert b U)) r s) : LeS (insert (bin d a b) U) r s := by
  intro e he hr
  rcases Finset.mem_insert.mp he with rfl | he
  · have ha := h a (Finset.mem_insert_self _ _)
    have hb := h b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    rw [Zap] at hr ⊢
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
    exact ⟨fun hm r s hl => ih.1 hm r s (ZcM hd hl),
      fun hm r1 r2 r3 r4 h12 h23 h34 => ih.2 hm r1 r2 r3 r4 (ZcM hd h12) (ZcM hd h23) (ZcM hd h34)⟩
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
        · rw [Zah, e2]; rfl
        · exact sub h12 e he hr
      have := mono r1 r2 l t1; rw [t2] at this; exact Bool.noConfusion this
    · have e3 : bit r3 a = true := ha h23 e2
      have l : LeS (insert (neg a) U) r3 r4 := by
        intro e he hr
        rcases Finset.mem_insert.mp he with rfl | he
        · rw [Zah, e3] at hr; exact Bool.noConfusion hr
        · exact sub h34 e he hr
      have := mono r3 r4 l t3; rw [t4] at this; exact Bool.noConfusion this
noncomputable def fmass (f : Row → Row) (S : Finset Sig) : Nat := ∑ s ∈ S, cost (Zn f (observe s))
lemma ZaQ (f : Row → Row) (x : Sig) (V : Finset Sig) :
    fmass f (insert x V) ≤ cost (Zn f (observe x)) + fmass f V := by
  classical
  by_cases hx : x ∈ V
  · rw [Finset.insert_eq_of_mem hx]; omega
  · unfold fmass; rw [Finset.sum_insert hx]
lemma ZcF (f : Row → Row) {x : Sig} {V : Finset Sig} (hx : x ∉ V) :
    fmass f (insert x V) = cost (Zn f (observe x)) + fmass f V := by
  classical
  unfold fmass; rw [Finset.sum_insert hx]
lemma Zao (f : Row → Row) (a : Sig) :
    Zn f (observe (neg a)) = inv (Zn f (observe a)) := by
  rw [Zkp]; rfl
lemma ZJ.contract {T : Sig} {n k m S} (h : ZJ T n k m S) (f : Row → Row)
    (nc : ¬ZC (Zn f (observe T))) :
    ∀ {roots : List (Zz Row)} {p bank}, ZI true roots p bank →
      (∀ s ∈ S, Zo true bank (Zn f (observe s))) →
      ∃ q next, ZI true roots q next ∧ Zo true next (Zn f (observe T)) ∧ q + fmass f S ≤ p + k := by
  refine ZJ.ind (motive := fun k _ S => ∀ {roots : List (Zz Row)} {p bank}, ZI true roots p bank →
      (∀ s ∈ S, Zo true bank (Zn f (observe s))) →
      ∃ q next, ZI true roots q next ∧ Zo true next (Zn f (observe T)) ∧ q + fmass f S ≤ p + k) ?_ ?_ ?_ h
  · intro k _ _ roots p bank hp hs
    refine ⟨p, bank, hp, hs T (Finset.mem_singleton_self _), ?_⟩
    unfold fmass; rw [Finset.sum_singleton]; simp only [cost, nc, ite_false]; omega
  · intro k m U a b d hd hk _ _ _ hf ih roots p bank hp hs
    have ha := hs a (Finset.mem_insert_self _ _)
    have hb := hs b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨q1, n1, r1, hz, inc, le1⟩ := Zdj roots d (Or.inl hd) hp ha hb
    rw [← Zbj, ← Zgv] at hz le1
    have hs' : ∀ s ∈ insert (bin d a b) U, Zo true n1 (Zn f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hz
      · exact inc _ (hs s (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm)))
    obtain ⟨q, nx, r2, hT, le2⟩ := ih r1 hs'
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [ZcF f hu] at le2
    have m1 := ZaQ f a (insert b U)
    have m2 := ZaQ f b U
    exact ⟨q, nx, r2, hT, by omega⟩
  · intro k m U a _ _ hf ih roots p bank hp hs
    have hs' : ∀ s ∈ insert (neg a) U, Zo true bank (Zn f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · rw [Zao]; exact ZaM rfl (hs a (Finset.mem_insert_self _ _))
      · exact hs s (Finset.mem_insert_of_mem hm)
    obtain ⟨q, nx, r2, hT, le2⟩ := ih hp hs'
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [ZcF f hu, Zao, Zdt] at le2
    have m1 := ZaQ f a U
    exact ⟨q, nx, r2, hT, by omega⟩
def ZaR (T Tp : Nat) : Bool := Nat.blt T (2 ^ 64) && (Nat.beq T Tp || Nat.beq T (Nat.xor Tp full))
lemma ZdQ {x : Nat} : W (Nat.xor x full) = neg (W x) := by
  apply Zam; intro r; rw [Zah, ZG, ZG, ZaO]
  have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
  rw [hfr]; cases x.testBit r.val <;> rfl
lemma ZcN {T Tp : Nat} (h : ZaR T Tp = true) : W T = W Tp ∨ W T = neg (W Tp) := by
  simp only [ZaR, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with e | e
  · exact Or.inl (by rw [Nat.eq_of_beq_eq_true e])
  · exact Or.inr (by rw [Nat.eq_of_beq_eq_true e, ZdQ])
lemma Zhz {T Tp : Nat} (h : ZaR T Tp = true) (f : Row → Row) {bank : List (Zz Row)}
    (ha : Zo true bank (Zn f (observe (W T)))) : Zo true bank (Zn f (observe (W Tp))) := by
  rcases ZcN h with e | e
  · rwa [← e]
  · rw [e, Zao] at ha
    have := ZaM rfl ha; rwa [ZaJ] at this
lemma Zvj {T Tp : Nat} (h : ZaR T Tp = true) (f : Row → Row)
    (nc : ¬ZC (Zn f (observe (W Tp)))) : ¬ZC (Zn f (observe (W T))) := by
  rcases ZcN h with e | e
  · rwa [e]
  · rw [e, Zao]; intro hc; exact nc (ZaJ (Zn f (observe (W Tp))) ▸ Zat hc)
def Zdw (k : Nat) (l : List Nat) (c : Zac) : Bool :=
  match ZaB true c.1 c.2.2.2 l 0 with
  | none => false
  | some s0 => Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s0)
lemma ZkK (f : Row → Row) {l : List Nat} (nd : (l.map W).Nodup) :
    fmass f (l.map W).toFinset = mass (l.map (RF f)) := by
  classical
  unfold fmass mass
  rw [List.sum_toFinset _ nd, List.map_map, List.map_map]
  rfl
lemma ZoZ {R : List Nat} {T Tp k : Nat} {l : List Nat} {c : Zac} (hc : Zcd true R Tp c) (hr : ZaR T Tp = true)
    (nd : (l.map W).Nodup) (h : Zdw k l c = true) : ∀ n m, ¬ZJ (W T) n k m (l.map W).toFinset := by
  intro n m run
  obtain ⟨f, roots, bank, dom, nc, hreach, hP, lo⟩ := hc
  unfold Zdw at h
  cases hr0 : ZaB true c.1 c.2.2.2 l 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h
    simp only [Nat.blt_eq, Nat.add_eq] at h
    obtain ⟨h1, hs0⟩ := Zbn dom hP l 0 s0 hr0
    have hs : ∀ s ∈ (l.map W).toFinset, Zo true bank (Zn f (observe s)) := by
      intro s hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      exact h1 x hx
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract f (Zvj hr f nc) hreach hs
    have hb := lo q nx r2 (Zhz hr f hT)
    rw [ZkK f nd] at le2
    have := Zkr dom l
    omega
def tbP (w r : Nat) : Bool := ZcA w (Nat.pow 2 r)
lemma Zof (w r : Nat) : tbP w r = w.testBit r := ZaG w r
def Zis (T m p q : Nat) (l : List Nat) : Bool :=
  Nat.blt p 64 && Nat.blt q 64 && tbP T p && !(tbP T q) &&
  l.all (fun e => bif Nat.beq m 0 then (!(tbP e p) || tbP e q) else (tbP e p == tbP e q))
lemma Zjy {T k m p q : Nat} {l : List Nat} (h : Zis T m p q l = true) :
    ∀ n, ¬ZJ (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [Zis, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', List.all_eq_true, Zof] at h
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
def ZdR (T m c : Nat) (l : List Nat) : Bool :=
  let r1 := c % 64
  let r2 := c / 64 % 64
  let r3 := c / 4096 % 64
  let r4 := c / 262144 % 64
  Nat.ble m 1 && tbP T r1 && !(tbP T r2) && tbP T r3 && !(tbP T r4) &&
  l.all (fun e => (!(tbP e r1) || tbP e r2) && (!(tbP e r2) || tbP e r3) && (!(tbP e r3) || tbP e r4))
lemma ZhA {T k m c : Nat} {l : List Nat} (h : ZdR T m c l = true) :
    ∀ n, ¬ZJ (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [ZdR, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', List.all_eq_true, Zof, Bool.or_eq_true] at h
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
def ZaX (w : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => bif Nat.beq x w then xs else x :: ZaX w xs
def Zkv (s : List Nat) (k m a b : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  [0, 1].flatMap fun o =>
    let z := nb o a b
    bif Nat.beq z 0 || Nat.beq z full || ZR z s then [] else
    [true, false].flatMap fun ka => [true, false].map fun kb => (z :: kept ka a (kept kb b rest), k - 1, m)
def Zkw (s : List Nat) (k m a : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  let z := Nat.xor a full
  bif ZR z s then [] else
  [true, false].map fun ka => (z :: kept ka a rest, k, m - 1)
def ZbW (s : List Nat) (k m : Nat) : List (List Nat × Nat × Nat) :=
  (bif Nat.blt 0 k then s.flatMap (fun a => s.flatMap (fun b =>
      bif Nat.blt a b then Zkv s k m a b (ZaX b (ZaX a s)) else [])) else []) ++
  (bif Nat.blt 0 m then s.flatMap (fun a => Zkw s k m a (ZaX a s)) else [])
abbrev Zj := List Nat × Nat × Nat
def ZbX (T : Nat) (cuts : List Zac) (D : List Zj) (CH : List Nat) (kid : List Nat) (k m h : Nat) : Bool :=
  bif Nat.blt h cuts.length then (match nth cuts h with | some c => Zdw k kid c | none => false) else
  let h1 := h - cuts.length
  bif Nat.blt h1 D.length then (match nth D h1 with
    | some e => Nat.ble k e.2.1 && Nat.ble m e.2.2 && Nat.beq e.1.length kid.length && kid.all (fun x => ZR x e.1)
    | none => false) else
  let h2 := h1 - D.length
  bif Nat.blt h2 4096 then Zis T m (h2 / 64) (h2 % 64) kid else
  match nth CH (h2 - 4096) with
  | some c => ZdR T m c kid
  | none => false
def Zit (T : Nat) (CP : List Nat) (kid : List Nat) (m : Nat) : Bool :=
  CP.any (fun c => bif Nat.blt c 4096 then Zis T m (c / 64) (c % 64) kid else ZdR T m (c - 4096) kid)
def Zbg (T : Nat) (cuts : List Zac) (D : List Zj) (CH CP : List Nat) : List (List Nat × Nat × Nat) → List Nat → Option (List Nat)
  | [], hs => some hs
  | (kid, k, m) :: ks, hs =>
    bif Nat.blt (k + 1) kid.length || Zit T CP kid m then Zbg T cuts D CH CP ks hs else
    match hs with
    | [] => none
    | h :: hs' => bif ZbX T cuts D CH kid k m h then Zbg T cuts D CH CP ks hs' else none
def Ziu (T : Nat) (cuts : List Zac) (D : List Zj) (CH CP : List Nat) (e : Zj) (hs : List Nat) : Option (List Nat) :=
  bif asc e.1 && !(ZR T e.1) then Zbg T cuts D CH CP (ZbW e.1 e.2.1 e.2.2) hs else none
def ZdC (T : Nat) (cuts : List Zac) (D : List Zj) (CH CP : List Nat) : List Zj → List Nat → Bool
  | [], _ => true
  | e :: es, hs => match Ziu T cuts D CH CP e hs with
    | none => false
    | some hs' => ZdC T cuts D CH CP es hs'
def Zqs (WS : List (List Nat)) (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, c => bif Nat.beq c 0 then [] else ZdN WS (c % B - 1) :: Zqs WS B f (c / B)
def Zm (WS : List (List Nat)) (B t : Nat) (cs : List Nat) : List Zj :=
  cs.map (fun c => (Zqs WS B 16 (c / 4), t - c % 4, c % 4))
def unW (n : Nat) : Nat → List Nat
  | 0 => []
  | f + 1 => n % 18446744073709551616 :: unW (n / 18446744073709551616) f
def Zl (nc nD : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | p, h :: hs =>
    bif Nat.ble 1048576 h then (nc + (p + (h - 1048576) - 128)) :: Zl nc nD (p + (h - 1048576) - 128) hs
    else h :: Zl nc nD (bif Nat.ble nc h && Nat.blt h (nc + nD) then h - nc else p) hs
def Zqt (T : Nat) (e : Zj) : Prop := ∀ n, ¬ZJ (W T) n e.2.1 e.2.2 (e.1.map W).toFinset
def Zd (T : Nat) (D : List Zj) : Prop := ∀ e ∈ D, Zqt T e
lemma ZdS (T : Nat) : Zd T [] := fun _ h => by cases h
lemma Za {T D1 D2} (h1 : Zd T D1) (h2 : Zd T D2) : Zd T (D1 ++ D2) := by
  intro e he; rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact h2 e h
lemma Zbw {T cuts D CH CP} : ∀ (ks : List (List Nat × Nat × Nat)) (hs r : List Nat),
    Zbg T cuts D CH CP ks hs = some r → ∀ x ∈ ks, (Nat.blt (x.2.1 + 1) x.1.length || Zit T CP x.1 x.2.2) = true ∨
      ∃ h, ZbX T cuts D CH x.1 x.2.1 x.2.2 h = true
  | [], _, _, _ => fun _ hx => by cases hx
  | (kid, k, m) :: ks, hs, r, hc => by
    intro x hx
    unfold Zbg at hc
    cases he : (Nat.blt (k + 1) kid.length || Zit T CP kid m)
    · rw [he] at hc; simp only [Bool.cond_false] at hc
      cases hs with
      | nil => cases hc
      | cons h hs' =>
        simp only at hc
        cases hh : ZbX T cuts D CH kid k m h
        · rw [hh] at hc; cases hc
        · rw [hh] at hc; simp only [Bool.cond_true] at hc
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inr ⟨h, hh⟩
          · exact Zbw ks hs' r hc x hx
    · rw [he] at hc; simp only [Bool.cond_true] at hc
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl he
      · exact Zbw ks hs r hc x hx
lemma Zpa {R : List Nat} {Tp T : Nat} {cuts : List Zac} {D : List Zj} {CH CP : List Nat}
    (hraw : ZaR T Tp = true) (hcuts : ∀ x ∈ cuts, Zcd true R Tp x) (hD : Zd T D)
    {kid : List Nat} {k m : Nat} (nd : (kid.map W).Nodup)
    (h : (Nat.blt (k + 1) kid.length || Zit T CP kid m) = true ∨ ∃ h, ZbX T cuts D CH kid k m h = true) :
    ∀ n, ¬ZJ (W T) n k m (kid.map W).toFinset := by
  intro n run
  rcases h with h | ⟨hh, h⟩
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · have := run.size
      rw [List.toFinset_card_of_nodup nd, List.length_map] at this
      simp only [Nat.blt_eq] at h; omega
    · obtain ⟨c, _, hc⟩ := List.any_eq_true.mp h
      cases hb : Nat.blt c 4096
      · rw [hb] at hc; exact ZhA hc n run
      · rw [hb] at hc; exact Zjy hc n run
  unfold ZbX at h
  cases hb : Nat.blt hh cuts.length
  · rw [hb] at h; simp only [Bool.cond_false] at h
    cases hb1 : Nat.blt (hh - cuts.length) D.length
    · rw [hb1] at h; simp only [Bool.cond_false] at h
      cases hb2 : Nat.blt (hh - cuts.length - D.length) 4096
      · rw [hb2] at h; simp only [Bool.cond_false] at h
        cases hn : nth CH (hh - cuts.length - D.length - 4096) with
        | none => rw [hn] at h; exact Bool.noConfusion h
        | some c => rw [hn] at h; exact ZhA h n run
      · rw [hb2] at h; simp only [Bool.cond_true] at h
        exact Zjy h n run
    · rw [hb1] at h; simp only [Bool.cond_true] at h
      cases hn : nth D (hh - cuts.length) with
      | none => rw [hn] at h; exact Bool.noConfusion h
      | some e =>
        rw [hn] at h
        simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨hk, hm⟩, hl⟩, hsub⟩ := h
        have de := hD e (Zbs hn)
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
      exact ZoZ (hcuts c (Zbs hn)) hraw nd h n m run
lemma Zcg {w : Nat} (hw : w < 2 ^ 64) : ∀ (l : List Nat), (∀ x ∈ l, x < 2 ^ 64) →
    (ZaX w l).map W = (l.map W).erase (W w)
  | [], _ => rfl
  | x :: xs, h => by
    have ih := Zcg hw xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases e : x = w
    · subst e; simp only [ZaX, Nat.beq_refl, Bool.cond_true, List.map_cons, List.erase_cons_head]
    · have ne : W x ≠ W w := fun h' => e (ZcL (h x (List.mem_cons_self ..)) hw h')
      simp only [ZaX, nbeq e, Bool.cond_false, List.map_cons]
      rw [List.erase_cons_tail (by simpa only [beq_iff_eq] using ne), ih]
lemma Zjz (w : Nat) : ∀ (l : List Nat), ∀ x ∈ ZaX w l, x ∈ l
  | [], _, h => by cases h
  | y :: ys, x, h => by
    unfold ZaX at h
    cases hb : Nat.beq y w
    · rw [hb] at h; simp only [Bool.cond_false] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (Zjz w ys x h)
    · rw [hb] at h; simp only [Bool.cond_true] at h
      exact List.mem_cons_of_mem _ h
lemma Zog {d : Nat} (hd : d < 2) (a b : Sig) : bin d a b = bin d b a := by
  have : d = 0 ∨ d = 1 := by omega
  rcases this with rfl | rfl
  · simp only [bin, ite_true, BitVec.and_comm]
  · simp only [bin, Nat.reduceEqDiff, ite_false, ite_true, BitVec.or_comm]
lemma Zkx {z : Nat} {s : List Nat} (h : z ∈ s) : ZR z s = true :=
  List.any_eq_true.mpr ⟨z, h, Nat.beq_refl z⟩
lemma Zpb (X : Sig) (U : Finset Sig) :
    (if decide (X ∈ U) then insert X (U.erase X) else U.erase X) = U := by
  by_cases h : X ∈ U
  · simp only [decide_eq_true h, ite_true, Finset.insert_erase h]
  · simp only [decide_eq_false h, Bool.false_eq_true, ite_false, Finset.erase_eq_of_notMem h]
lemma ZjA {z : Nat} {s : List Nat} (h : W z ∉ (s.map W).toFinset) : ZR z s = false := by
  cases hm1 : ZR z s
  · rfl
  · obtain ⟨w, hw, ew⟩ := List.any_eq_true.mp hm1
    exact absurd (List.mem_toFinset.mpr (List.mem_map_of_mem hw)) (by rw [Nat.eq_of_beq_eq_true ew]; exact h)
lemma ZkL {R : List Nat} {Tp T : Nat} {cuts : List Zac} {D : List Zj} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaR T Tp = true) (hcuts : ∀ x ∈ cuts, Zcd true R Tp x) (hD : Zd T D)
    {e : Zj} {hs r : List Nat} (h : Ziu T cuts D CH CP e hs = some r) : Zqt T e := by
  classical
  obtain ⟨s, k, m⟩ := e
  unfold Ziu at h
  cases hst : (asc s && !(ZR T s))
  · rw [hst] at h; cases h
  rw [hst] at h; simp only [Bool.cond_true] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hst
  obtain ⟨hasc, hTs⟩ := hst
  obtain ⟨snd, swnd⟩ := Zhv hasc
  have s64 := (Zjk hasc).2
  have allk := Zbw _ hs r h
  have memS : ∀ {A : Sig}, A ∈ (s.map W).toFinset → ∃ a ∈ s, W a = A := by
    intro A hA; exact List.mem_map.mp (List.mem_toFinset.mp hA)
  have kill : ∀ x ∈ ZbW s k m, (x.1.map W).Nodup → ∀ n, ¬ZJ (W T) n x.2.1 x.2.2 (x.1.map W).toFinset :=
    fun x hx nd => Zpa hraw hcuts hD nd (allk x hx)
  have s64' : ∀ x ∈ s, x < 2 ^ 64 := s64
  intro n run
  cases n with
  | zero =>
    obtain ⟨eq, _⟩ := run
    have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [ZcL (s64 a ha) hT ea] at ha
    rw [Zkx ha] at hTs; exact Bool.noConfusion hTs
  | succ n =>
  rcases run with ⟨eq, _⟩ | ⟨U, A, B, d, hd, hk, hS, hA, hB, hAB, hf, tail⟩ | ⟨U, A, hm, hS, hA, hf, tail⟩
  · have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [ZcL (s64 a ha) hT ea] at ha
    rw [Zkx ha] at hTs; exact Bool.noConfusion hTs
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
        rw [Zgx]; rcases hcase with ⟨ex, ey⟩ | ⟨ex, ey⟩
        · rw [ex, ey]
        · rw [ex, ey, Zog hd]
      have hf' : W (nb d x y) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
      let rest := ZaX y (ZaX x s)
      let ka := decide (W x ∈ U)
      let kb := decide (W y ∈ U)
      let kid : List Nat × Nat × Nat := (nb d x y :: kept ka x (kept kb y rest), k - 1, m)
      have rest_map : rest.map W = ((s.map W).erase (W x)).erase (W y) := by
        have h1 := Zcg (s64 x hx) s s64'
        have h2 := Zcg (s64 y hy) (ZaX x s) (fun t ht => s64 t (Zjz _ _ t ht))
        rw [h1] at h2; exact h2
      have kmem : kid ∈ ZbW s k m := by
        unfold ZbW
        apply List.mem_append_left
        rw [Nat.blt_eq.mpr hk]; simp only [Bool.cond_true]
        refine List.mem_flatMap.mpr ⟨x, hx, List.mem_flatMap.mpr ⟨y, hy, ?_⟩⟩
        rw [Nat.blt_eq.mpr hxy]; simp only [Bool.cond_true]
        unfold Zkv
        refine List.mem_flatMap.mpr ⟨d, by have : d = 0 ∨ d = 1 := by omega
                                           rcases this with rfl | rfl <;> simp, ?_⟩
        have c1 : (Nat.beq (nb d x y) 0 || Nat.beq (nb d x y) full || ZR (nb d x y) s) = false := by
          simp only [Bool.or_eq_false_iff]
          exact ⟨⟨nbeq fun e => zp.1 (by rw [Zeq, e]; rfl), nbeq fun e => zp.2 (by rw [Zeq, e, ZnQ])⟩, ZjA hf'⟩
        dsimp only; rw [c1]; simp only [Bool.cond_false]
        exact List.mem_flatMap.mpr ⟨ka, by cases ka <;> simp, List.mem_map.mpr ⟨kb, by cases kb <;> simp, rfl⟩⟩
      have kmap : kid.1.map W = W (nb d x y) :: kept ka (W x) (kept kb (W y) (((s.map W).erase (W x)).erase (W y))) := by
        simp only [kid, List.map_cons, ZbZ, ← rest_map]
      have restS : (((s.map W).erase (W x)).erase (W y)).toFinset = (U.erase (W x)).erase (W y) := by
        rw [Zbf (swnd.erase _), Zbf swnd, Seq]
        ext j; simp only [Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
               fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
      have hxy' : W x ≠ W y := fun e => (Nat.ne_of_lt hxy) (ZcL (s64 x hx) (s64 y hy) e)
      have kfin : (kid.1.map W).toFinset = insert (bin d (W a) (W b)) U := by
        rw [kmap, List.toFinset_cons, ZaK, ZaK, restS, Zeq]
        congr 1
        exact ZaF (W x) (W y) U
      have rnd : (((s.map W).erase (W x)).erase (W y)).Nodup := (swnd.erase _).erase _
      have xr : W x ∉ ((s.map W).erase (W x)).erase (W y) := fun h => swnd.not_mem_erase (List.mem_of_mem_erase h)
      have yr : W y ∉ ((s.map W).erase (W x)).erase (W y) := (swnd.erase _).not_mem_erase
      have nd : (kid.1.map W).Nodup := by
        rw [kmap]
        refine List.nodup_cons.mpr ⟨?_, ZaA ka _ _ (ZaA kb _ _ rnd yr) ?_⟩
        · intro hz
          apply hf'
          apply List.mem_toFinset.mpr
          rcases Zau hz with e | hz
          · rw [e]; exact List.mem_map_of_mem hx
          rcases Zau hz with e | hz
          · rw [e]; exact List.mem_map_of_mem hy
          · exact List.mem_of_mem_erase (List.mem_of_mem_erase hz)
        · intro hz; rcases Zau hz with e | hz
          · exact hxy' e
          · exact xr hz
      exact kill kid kmem nd n (kfin ▸ tail)
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · exact key a b ha hb hlt (Or.inl ⟨rfl, rfl⟩)
    · exact key b a hb ha hlt (Or.inr ⟨rfl, rfl⟩)
  · obtain ⟨a, ha, rfl⟩ := memS (hS ▸ Finset.mem_insert_self _ _)
    have Zeq : neg (W a) = W (Nat.xor a full) := ZdQ.symm
    have hf' : W (Nat.xor a full) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
    let rest := ZaX a s
    let ka := decide (W a ∈ U)
    let kid : List Nat × Nat × Nat := (Nat.xor a full :: kept ka a rest, k, m - 1)
    have rest_map : rest.map W = (s.map W).erase (W a) := Zcg (s64 a ha) s s64'
    have kmem : kid ∈ ZbW s k m := by
      unfold ZbW
      apply List.mem_append_right
      rw [Nat.blt_eq.mpr hm]; simp only [Bool.cond_true]
      refine List.mem_flatMap.mpr ⟨a, ha, ?_⟩
      unfold Zkw
      dsimp only; rw [ZjA hf']; simp only [Bool.cond_false]
      exact List.mem_map.mpr ⟨ka, by cases ka <;> simp, rfl⟩
    have kmap : kid.1.map W = W (Nat.xor a full) :: kept ka (W a) ((s.map W).erase (W a)) := by
      simp only [kid, List.map_cons, ZbZ, ← rest_map]
    have kfin : (kid.1.map W).toFinset = insert (neg (W a)) U := by
      rw [kmap, List.toFinset_cons, ZaK, Zbf swnd, hS, Zeq]
      congr 1
      rw [Finset.erase_insert_eq_erase]
      exact Zpb (W a) U
    have nd : (kid.1.map W).Nodup := by
      rw [kmap]
      refine List.nodup_cons.mpr ⟨?_, ZaA ka _ _ (swnd.erase _) swnd.not_mem_erase⟩
      intro hz
      apply hf'
      apply List.mem_toFinset.mpr
      rcases Zau hz with e | hz
      · rw [e]; exact List.mem_map_of_mem ha
      · exact List.mem_of_mem_erase hz
    exact kill kid kmem nd n (kfin ▸ tail)
lemma ZjB {R : List Nat} {Tp T : Nat} {cuts : List Zac} {D : List Zj} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaR T Tp = true) (hcuts : ∀ x ∈ cuts, Zcd true R Tp x) (hD : Zd T D) :
    ∀ (D' : List Zj) (hs : List Nat), ZdC T cuts D CH CP D' hs = true → Zd T D'
  | [], _, _ => ZdS T
  | e :: es, hs, h => by
    unfold ZdC at h
    cases hst : Ziu T cuts D CH CP e hs with
    | none => rw [hst] at h; exact Bool.noConfusion h
    | some hs' =>
      rw [hst] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ZkL hT hraw hcuts hD hst
      · exact ZjB hT hraw hcuts hD es hs' h x hx
lemma Zdn {l : List Sig} {i : Nat} {x : Sig} (h : l.getD i zero = x) (hx : x ≠ zero) : x ∈ l := by
  rw [List.getD_eq_getElem?_getD] at h
  cases e : l[i]? with
  | none => rw [e] at h; exact absurd h.symm hx
  | some y => rw [e] at h; simp only [Option.getD_some] at h; rw [← h]; exact List.mem_of_getElem? e
lemma ZkM (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper (gv w g)) (hn : gv w g ∉ w) :
    (ZM g = false ∧ ∃ d a b, d < 2 ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ gv w g = bin d a b) ∨
    (ZM g = true ∧ ∃ a ∈ w, proper a ∧ gv w g = neg a) := by
  cases hg : ZM g
  · left
    refine ⟨rfl, ?_⟩
    have e : w.map (nrm false) = w := by
      conv_rhs => rw [← List.map_id w]
      exact List.map_congr_left (fun a _ => Zbx a)
    have r := ZoU false w g h (fun _ => hg)
    rw [e] at r
    rcases r with r | ⟨_, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
    · unfold ZaE represented at r; rw [Zbx] at r
      exact absurd hp (r.resolve_left hn)
    · rw [Zbx] at eq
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
      have pa := ZbY hp
      exact ⟨w.getD i zero, Zdn rfl pa.1, pa, rfl⟩
lemma Zpc {T : Sig} (gs : List Gate) (w : List Sig)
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
      rcases ZkM w g (legal g (List.mem_cons_self ..)) zp hzw with ⟨hg, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩ | ⟨hg, a, ha, pa, eq⟩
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
lemma Zkg {T p0 p1 p2 p3 : Nat} (hnm : ZkJ T p0 p1 p2 p3 = true) (C : Circuit)
    (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) : 2 ≤ C.gates.countP ZM := by
  classical
  simp only [ZkJ, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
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
      rw [correct]; unfold fOf; have := Zoc ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP ZM) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, ZM g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        ZaC C.gates (ZaW C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (ZbC p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP ZM = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := ZdO C.gates h1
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
        ZaC pre (ZaW pre lgpre hpre) (x p0) (x p1) rfl (ZbC p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        ZaC pre (ZaW pre lgpre hpre) (x p1) (x p2) rfl (ZbC p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        ZaC pre (ZaW pre lgpre hpre) (x p2) (x p3) rfl (ZbC p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [ZbB, ZbB]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [ZbB, ZbB]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := Zbk g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := Zbk g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := ZdP l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply ZaC post (ZaW post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := Zbk g hgop hpre01 hv1
        have hstep01 := ZdP l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply ZaC post (ZaW post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  exact twoNots
lemma ZdD {T Tp V Lf p0 p1 p2 p3 : Nat} {E}
    (hraw : ZaR T Tp = true) (hnm : ZkJ T p0 p1 p2 p3 = true)
    (hB : Zw Tp [0, 1, 2, 3, 4, 5] E = true) (hf : ZN true [0, 1, 2, 3, 4, 5] Tp Lf) (hV : V ≤ Lf + 3)
    (hroot : Zd T [([0, 1, 2, 3, 4, 5].map xN, V - 3, 2)])
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have two := Zkg hnm C legal correct
  have hsum := Zjx C.gates
  have b := Zby hB
  have hT64 : T < 2 ^ 64 := by simp only [ZaR, Bool.and_eq_true, Nat.blt_eq] at hraw; exact hraw.1
  have pT : proper (W T) := by
    rcases ZcN hraw with e | e
    · rw [e]; exact b.2.2.2.2.2
    · rw [e]; apply ZbY; rw [Zjg]; exact b.2.2.2.2.2
  have goalEq : (execute C.gates ZV).getD C.output zero = W T := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (Zku C legal C.output r).trans ((correct (sample r)).trans (Zjv T r).symm)
  obtain ⟨n, S, run, sub⟩ := Zpc C.gates ZV legal pT (Zdn goalEq pT.1)
  have eqS : S = ZV.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha)
      have hd' : bit r (W T) ≠ bit s (W T) := by
        rcases ZcN hraw with e | e
        · rwa [e]
        · rw [e, Zah, Zah]; intro h'; exact hd (by simpa only [Bool.not_inj_iff] using h')
      obtain ⟨v, hv, hne⟩ := run.diff r s hd'
      by_cases veq : v = a
      · exact veq ▸ hv
      · exact absurd (iso v (sub v hv) veq) hne
  rw [eqS] at run
  by_cases m3 : 3 ≤ C.gates.countP ZM
  · have nc : ¬ZC (Zn id (observe (W T))) := ZaU pT
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract id nc (ZI.start (u := true) (roots := ZV.map observe))
      (fun s hs => Or.inl (List.mem_map_of_mem (List.mem_toFinset.mp hs)))
    have := hf q nx r2 (Zhz hraw id hT)
    omega
  · have m2 : C.gates.countP ZM = 2 := by omega
    rw [m2] at run
    have run' := run.mono (k' := V - 3) (m' := 2) (by omega) (Nat.le_refl _)
    have e : (([0, 1, 2, 3, 4, 5].map xN).map W).toFinset = ZV.toFinset := by
      simp only [ZV, Zae, List.map_map]; rfl
    exact hroot _ (List.mem_singleton_self _) n (by rw [e]; exact run')
def w0 : Nat := 0xffff0000ffff0000
def w1 : Nat := 0xcccccccccccccccc
def w2 : Nat := 0xff00ff00ff00ff00
def w3 : Nat := 0xffffffff00000000
def w4 : Nat := 0xf0f0f0f0f0f0f0f0
def w5 : Nat := 0xaaaaaaaaaaaaaaaa
def w6 : Nat := 0x8888888888888888
def w7 : Nat := 0xfffff0f0fffff0f0
def w8 : Nat := 0xff88ff88ff88ff88
def w9 : Nat := 0xffffccccffffcccc
def w10 : Nat := 0xccccc0c0ccccc0c0
def w11 : Nat := 0x77007700770077
def w12 : Nat := 0x333300003333
def w13 : Nat := 0xffff8888ffff8888
def w14 : Nat := 0xffffffffffff0000
def w15 : Nat := 0xcccccccc00000000
def w16 : Nat := 0xc0c0c0c0c0c0c0c0
def w17 : Nat := 0x3f3f00003f3f
def w18 : Nat := 0xffffc0c0ffffc0c0
def w19 : Nat := 0x777700007777
def w20 : Nat := 0xaaaaa0a0aaaaa0a0
def w21 : Nat := 0x8888808088888080
def w22 : Nat := 0xffccffccffccffcc
def w23 : Nat := 0x33003300330033
def w24 : Nat := 0xfffffffff0f0f0f0
def w25 : Nat := 0xf0f0f0f000000000
def w26 : Nat := 0xfcfcfcfcfcfcfcfc
def w27 : Nat := 0xffffffffc0c0c0c0
def w28 : Nat := 0xaaaa8080aaaa8080
def w29 : Nat := 0xaa88aa88aa88aa88
def w30 : Nat := 0xaaaa8888aaaa8888
def w31 : Nat := 0xccccccccc0c0c0c0
def w32 : Nat := 0xcccc0000cccc0000
def w33 : Nat := 0xfcfcfcfc00000000
def w34 : Nat := 0xffffffffccccc0c0
def w35 : Nat := 0xfff0fff0fff0fff0
def w36 : Nat := 0x3f3f00000000
def w37 : Nat := 0xffffccccffff0000
def w38 : Nat := 0xcccc0000cccc
def w39 : Nat := 0xffffff00ffffff00
def w40 : Nat := 0xfffffffffffff0f0
def w41 : Nat := 0xffff00000000
def w42 : Nat := 0xcccccccccccc0000
def w43 : Nat := 0xffffcccc00000000
def w44 : Nat := 0xffccf0c0ffccf0c0
def w45 : Nat := 0x330f3f00330f3f
def w46 : Nat := 0xf8f8f8f8f8f8f8f8
def w47 : Nat := 0xff00f000ff00f000
def w48 : Nat := 0xf0f0c0c0f0f0c0c0
def w49 : Nat := 0xa0a0a0a0a0a0a0a0
def w50 : Nat := 0xa8a8a8a8a8a8a8a8
def w51 : Nat := 0xffffffffcccccccc
def w52 : Nat := 0xfcfcf0f0fcfcf0f0
def w53 : Nat := 0xff00ffccff00ffcc
def w54 : Nat := 0xffffffffff00ff00
def w55 : Nat := 0xffffffffffffc0c0
def w56 : Nat := 0x707000007070
def w57 : Nat := 0xf0f00000f0f0
def w58 : Nat := 0x33333333
def w59 : Nat := 0xffffa0a0ffffa0a0
def w60 : Nat := 0xfffff8f8fffff8f8
def w61 : Nat := 0x33333f3f
def w62 : Nat := 0xff00ffffff00ff00
def w63 : Nat := 0xff00ff
def w64 : Nat := 0xccccccccccccc0c0
def w65 : Nat := 0xffff0000ffff3333
def w66 : Nat := 0x3c3c00003c3c
def w67 : Nat := 0xaa00aa00aa00aa
def w68 : Nat := 0xfffff0f0f0f0f0f0
def w69 : Nat := 0xeeeeececeeeeecec
def w70 : Nat := 0xffccffc0ffccffc0
def w71 : Nat := 0xffffccccffffc0c0
def w72 : Nat := 0xc0c0c0c0c0c0c0c
def w73 : Nat := 0xf0f0fffff0f0f0f0
def w74 : Nat := 0xffff000000000000
def w75 : Nat := 0xfffff0f000000000
def w76 : Nat := 0xffff3333ffff3333
def w77 : Nat := 0xaaaa0000aaaa0000
def w78 : Nat := 0xf0f00000f0f00000
def w79 : Nat := 0xf0c0f0c0f0c0f0c0
def w80 : Nat := 0xf0f0f0f0f0f00000
def w81 : Nat := 0xffccffcc00000000
def w82 : Nat := 0x33003f0033003f
def w83 : Nat := 0xffff8080ffff8080
def w84 : Nat := 0xffffffff88888888
def w85 : Nat := 0xffccffccff00ff00
def w86 : Nat := 0xfffff0f0ffff0000
def w87 : Nat := 0x303000003030
def w88 : Nat := 0x33003300ff00ff
def w89 : Nat := 0x333300003f3f
def w90 : Nat := 0xaaaabfbfaaaabfbf
def w91 : Nat := 0xaaaaaaaa00000000
def w92 : Nat := 0xcccccccccc00cc00
def w93 : Nat := 0xf0f3f3f0f0f3f3f
def w94 : Nat := 0xffffccccf0f0c0c0
def w95 : Nat := 0xfffffffff0f0c0c0
def w96 : Nat := 0xecececececececec
def w97 : Nat := 0x3f3f3f3f00000000
def w98 : Nat := 0xff00f000ff00f0
def w99 : Nat := 0xfcfcfcfcf0f0f0f0
def w100 : Nat := 0xffff0000ffff00ff
def w101 : Nat := 16191
def w102 : Nat := 0xf3f00000f3f
def w103 : Nat := 0x88888c8c88888c8c
def w104 : Nat := 0x33333f3f00000000
def w105 : Nat := 0xffff3030ffff3030
def w106 : Nat := 0xfafaf0f0fafaf0f0
def w107 : Nat := 0xfffffff0fffffff0
def w108 : Nat := 0xffffffffffff8888
def w109 : Nat := 0xfffff0c0fffff0c0
def w110 : Nat := 0x33330f0f3f3f
def w111 : Nat := 0xff88ff80ff88ff80
def w112 : Nat := 0x77007000770070
def w113 : Nat := 0x7777707077777070
def w114 : Nat := 0xf0f0f3f3f0f0f3f3
def w115 : Nat := 0xccccccccccffccff
def w116 : Nat := 0x777700000000
def w117 : Nat := 0x77007700000000
def w118 : Nat := 0x88888888bbbbbbbb
def w119 : Nat := 0xff88f080ff88f080
def w120 : Nat := 0xaa88a080aa88a080
def w121 : Nat := 0xffffffffffccf0c0
def w122 : Nat := 0x77007f0077007f
def w123 : Nat := 0x3030303030303030
def w124 : Nat := 0xff000000ff00
def w125 : Nat := 0xc0c0ccccc0c0c0c0
def w126 : Nat := 0xc0c0ffffc0c0c0c0
def w127 : Nat := 0xf0f0f0f00000000
def w128 : Nat := 0xc0c00000c0c
def w129 : Nat := 0xf0f0f0f0c0c0c0c0
def w130 : Nat := 0xfffffcfcfffffcfc
def w131 : Nat := 0xff33ff33ff33ff33
def w132 : Nat := 0xf0f0f0f3f3f3f3f
def w133 : Nat := 0xf080f080f080f080
def w134 : Nat := 0xff88ff8800000000
def w135 : Nat := 0xfff8fff8fff8fff8
def w136 : Nat := 0xffffff88ffffff88
def w137 : Nat := 0xffaaffa0ffaaffa0
def w138 : Nat := 0xaaaaaaaaaaaaa0a0
def w139 : Nat := 0xccccc0c000000000
def w140 : Nat := 0xfffffffff0c0f0c0
def w141 : Nat := 0x70007000700070
def w142 : Nat := 0xff00ff3fff00ff00
def w143 : Nat := 0x770f7f00770f7f
def w144 : Nat := 0xaa00aa00aa00aa00
def w145 : Nat := 0xcccc0000cccccccc
def w146 : Nat := 0xaaaaaaaa88888888
def w147 : Nat := 0xc0c0c0c000000000
def w148 : Nat := 0xf0f0f0f0f000f000
def w149 : Nat := 0xfcfcccccfcfccccc
def w150 : Nat := 0xffc0ffc0ffc0ffc0
def w151 : Nat := 0xffffcccccccccccc
def w152 : Nat := 0xffffffffcccc0000
def w153 : Nat := 0xfffffffff0f00000
def w154 : Nat := 0xffffffff00003333
def w155 : Nat := 0xf0f0f0f0fff0fff
def w156 : Nat := 0xf3f0f3f0f3f0f3f
def w157 : Nat := 0xcc88cc88cc88cc88
def w158 : Nat := 0xff880000ff880000
def w159 : Nat := 0xffffffffff88ff88
def w160 : Nat := 0xffffa8a8ffffa8a8
def w161 : Nat := 0xffffaa88ffffaa88
def w162 : Nat := 0xccccc0c0c0c0c0c0
def w163 : Nat := 0xffffffc0ffffffc0
def w164 : Nat := 0xfffff3f3fffff3f3
def w165 : Nat := 0x3f3f3f3f3f3f
def w166 : Nat := 0x8888888888888080
def w167 : Nat := 0x8888888888ff88ff
def w168 : Nat := 0xfffffffff080f080
def w169 : Nat := 0xfff8f0f0fff8f0f0
def w170 : Nat := 0xff00ff77ff00ff00
def w171 : Nat := 0x7f7f00007f7f
def w172 : Nat := 0x88888080bbbbbfbf
def w173 : Nat := 0x8888b3b38888b3b3
def w174 : Nat := 0xa0a0a0a0a0a0a0a
def w175 : Nat := 0xffff00aaffff00aa
def w176 : Nat := 0xffff3f3f00000000
def w177 : Nat := 0xccccffffcccccccc
def w178 : Nat := 0xc0c00000c0c0
def w179 : Nat := 0xcccc00000000
def w180 : Nat := 0xf0f00000f0f0f0f0
def w181 : Nat := 0x3333333300000000
def w182 : Nat := 0xccc0ccc0ccc0ccc0
def w183 : Nat := 0xfcfc0000fcfc0000
def w184 : Nat := 0xfff0fff0ff00ff00
def w185 : Nat := 0x333333333333
def w186 : Nat := 0xf000f00ff00ff
def w187 : Nat := 0x30003000300030
def w188 : Nat := 0xf0f3f0f3f0f3f0f3
def w189 : Nat := 0xf0f08080f0f08080
def w190 : Nat := 0xf8f88888f8f88888
def w191 : Nat := 0xffff888888888888
def w192 : Nat := 0xffffc0c0c0c0c0c0
def w193 : Nat := 0xfffffcfc00000000
def w194 : Nat := 30583
def w195 : Nat := 0x3f0000003f
def w196 : Nat := 0x7700000077
def w197 : Nat := 0x33003000330030
def w198 : Nat := 0xffff0077ffff0077
def w199 : Nat := 0xf7f0f7f0f7f0f7f
def w200 : Nat := 0xff88f888ff88f888
def w201 : Nat := 0x330f3f
def w202 : Nat := 0x777700007070
def w203 : Nat := 0xf0f0f7f7f0f0f0f0
def w204 : Nat := 0x5050505050505050
def w205 : Nat := 0xeeeeeeeeeeeeeeee
def w206 : Nat := 0xf000f000f000f00
def w207 : Nat := 0xf0faf0faf0faf0fa
def w208 : Nat := 0xaaa0aaa0aaa0aaa0
def w209 : Nat := 0xff0cff0cff0cff0c
def w210 : Nat := 0xcc00cc00cc00cc
def w211 : Nat := 0xf000f0f0f000f000
def w212 : Nat := 0xcccc0c0ccccc0c0c
def w213 : Nat := 0xeeeeeeeecccccccc
def w214 : Nat := 0xfff0fff000000000
def w215 : Nat := 0xff00ff33ff00ff33
def w216 : Nat := 0xffffffff00330033
def w217 : Nat := 0x3f003f003f003f
def w218 : Nat := 0xa8a8a0a0a8a8a0a0
def w219 : Nat := 0xc8c8c0c0c8c8c0c0
def w220 : Nat := 0xcccc0000c0c00000
def w221 : Nat := 0xcccc8080cccc8080
def w222 : Nat := 0xccccc0c0cccc0000
def w223 : Nat := 0xccccccc0ccccccc0
def w224 : Nat := 0xececececa0a0a0a0
def w225 : Nat := 0xfcfcfcfcfcfc0000
def w226 : Nat := 0xffccffccf0c0f0c0
def w227 : Nat := 0xffccffccffcc0000
def w228 : Nat := 0xffccffccffccff00
def w229 : Nat := 0xffffececffffecec
def w230 : Nat := 0xffffc0c000000000
def w231 : Nat := 0xffffc0c0ffff0000
def w232 : Nat := 0xffffccccff00cc00
def w233 : Nat := 0xffffccccffffcc00
def w234 : Nat := 0xfffffcfcffff0000
def w235 : Nat := 0x770077
def w236 : Nat := 0x3333000033ff
def w237 : Nat := 0x333300ff33ff
def w238 : Nat := 0xff00ff3fff00ff3f
def w239 : Nat := 0x557700005577
def w240 : Nat := 0xfffff0f3fffff0f3
def w241 : Nat := 0x330033003300ff
def w242 : Nat := 0x3300330f3f0f3f
def w243 : Nat := 0xf0f7f0f7f0f7f0f7
def w244 : Nat := 0xffffffff00770077
def w245 : Nat := 0x707777707077777
def w246 : Nat := 0xf0f7f7f0f0f7f7f
def w247 : Nat := 0xffffffff88888080
def w248 : Nat := 0xffffffffff880000
def w249 : Nat := 0xaa88aa80aa88aa80
def w250 : Nat := 0xffffffffaaaa8080
def w251 : Nat := 0xaaaaa080aaaaa080
def w252 : Nat := 0xeeeeececaaaaa0a0
def w253 : Nat := 0xaaaaaa80aaaaaa80
def w254 : Nat := 0xff000000ff003300
def w255 : Nat := 0xffccf0c0ff00f000
def w256 : Nat := 0x3f3f00003030
def w257 : Nat := 0x8888f8f88888f8f8
def w258 : Nat := 0x8888ffff88888888
def w259 : Nat := 0x330f3f00000000
def w260 : Nat := 0xff33ff3fff33ff3f
def w261 : Nat := 0x330f3f00ff0fff
def w262 : Nat := 0xf0f7f0f7f0f0f0f0
def w263 : Nat := 0x77077700770777
def w264 : Nat := 0xffff8888ffffbbbb
def w265 : Nat := 0xccccc0c0ccffc0f0
def w266 : Nat := 0xffffc0c0ffffc0f0
def w267 : Nat := 0xffff8c8cffff8c8c
def w268 : Nat := 0xff88ff8cff88ff8c
def w269 : Nat := 0xa8a8bcbca8a8bcbc
def w270 : Nat := 0xaaaa8080aaaabfbf

def Zdx : Nat := 7378697629483820646
def ZjC : List Nat := [0,1]
def Zvk : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
lemma ZgF : Zw Zdx ZjC Zvk = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zvl : List ZA := []
lemma Zrx : ∀ p ∈ Zvl, Zc true ZjC Zdx p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZAb : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZkN : ZH := (ZAb.map (ZK true Zvl),[],[[]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyp : ZD true ZjC Zdx ZkN := Zy (Zt Zrx (by decide +kernel)) (by decide +kernel)
def Zyq : List Nat := [2,4]
def Zyr : List Nat := [1,8]
def Zvm := Zf ZkN.cuts
def Zvn := Zf (ZkN.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvo : ZB true ZjC Zdx Zvk ZkN 0 0 3 2 2 4 5 15 Zyq Zyr Zvm Zvn := Zv ZgF Zyp (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAc : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZjD : List (List Nat) := [[w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvp : Zr true Zdx 2 ZjD := Zi (nl := 0) (nx := []) (Zb ZAc 0 []) Zvo (Zp true Zdx 1) rfl rfl (by decide +kernel)
def ZBy := Zf ZjD
set_option maxRecDepth 16384 in
lemma ZBz : 1 = ZjD.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZkO : ZN true ZjC Zdx 3 := Zs ZgF Zvp (by decide +kernel)

def ZcG : Nat := 3182967604875373612
def ZgG : List Nat := [0,1,2]
def Zvq : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
lemma ZjE : Zw ZcG ZgG Zvq = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zvr : Zc true ZgG ZcG (170,3,[1,2],false) := Zk (w := 1) ZjE ZgF ZkO (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zpd : List ZA := [(170,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zry : ∀ p ∈ Zpd, Zc true ZgG ZcG p := by
  intro p hp
  simp only [Zpd, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zvr
set_option maxRecDepth 16384 in
def ZAd : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZkP : ZH := (ZAd.map (ZK true Zpd),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zys : ZD true ZgG ZcG ZkP := Zy (Zt Zry (by decide +kernel)) (by decide +kernel)
def Zyt : List Nat := [4,8,32]
def Zyu : List Nat := [1,2,16,64,128]
def Zvs := Zf ZkP.cuts
def Zvt := Zf (ZkP.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvu : ZB true ZgG ZcG Zvq ZkP 1 1 31 3 5 32 1057 32767 Zyt Zyu Zvs Zvt := Zv ZjE Zys (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAe : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZjF : List (List Nat) := [[w5,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvv : Zr true ZcG 3 ZjF := Zi (nl := 0) (nx := []) (Zb ZAe 2 [480]) Zvu (Zp true ZcG 2) rfl rfl (by decide +kernel)
def ZBA := Zf ZjF
set_option maxRecDepth 16384 in
lemma ZBB : 1 = ZjF.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvw : ZN true ZgG ZcG 4 := Zs ZjE Zvv (by decide +kernel)

def ZcH : Nat := 1880844493789993498
def ZgH : List Nat := [0,1,2]
def Zvx : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
lemma Zdy : Zw ZcH ZgH Zvx = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zvy : Zc true ZgH ZcH (51,3,[0,2],false) := Zk (w := 0) Zdy ZgF ZkO (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zpe : List ZA := [(51,3,[0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrz : ∀ p ∈ Zpe, Zc true ZgH ZcH p := by
  intro p hp
  simp only [Zpe, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zvy
set_option maxRecDepth 16384 in
def ZAf : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZkQ : ZH := (ZAf.map (ZK true Zpe),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyv : ZD true ZgH ZcH ZkQ := Zy (Zt Zrz (by decide +kernel)) (by decide +kernel)
def Zyw : List Nat := [2,8,16]
def Zyx : List Nat := [1,4,32,64,128]
def Zvz := Zf ZkQ.cuts
def ZvA := Zf (ZkQ.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvB : ZB true ZgH ZcH Zvx ZkQ 1 1 31 3 5 32 1057 32767 Zyw Zyx Zvz ZvA := Zv Zdy Zyv (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAg : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZjG : List (List Nat) := [[w5,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvC : Zr true ZcH 3 ZjG := Zi (nl := 0) (nx := []) (Zb ZAg 2 [480]) ZvB (Zp true ZcH 2) rfl rfl (by decide +kernel)
def ZBC := Zf ZjG
set_option maxRecDepth 16384 in
lemma ZBD : 1 = ZjG.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZkR : ZN true ZgH ZcH 4 := Zs Zdy ZvC (by decide +kernel)

def Zch : Nat := 1736164148113840152
def ZjH : List Nat := [0,1,2]
def ZvD : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
lemma ZjI : Zw Zch ZjH ZvD = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZvE : List ZA := []
lemma ZrA : ∀ p ∈ ZvE, Zc true ZjH Zch p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZAh : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZkS : ZH := (ZAh.map (ZK true ZvE),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyy : ZD true ZjH Zch ZkS := Zy (Zt ZrA (by decide +kernel)) (by decide +kernel)
def Zyz : List Nat := [8,16]
def ZyA : List Nat := [1,2,4,32,64,128]
def ZvF := Zf ZkS.cuts
def ZvG := Zf (ZkS.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjJ : ZB true ZjH Zch ZvD ZkS 0 0 63 2 6 64 65 4095 Zyz ZyA ZvF ZvG := Zv ZjI Zyy (by decide +kernel)
set_option maxRecDepth 16384 in
def Zpf : List (List Nat) := [[0,1,2,11,10,8,5,3,9,4,7,6,12,13,14]]
set_option maxRecDepth 16384 in
def ZjK : List (List Nat) := [[w174,w204,w1],[w72,w123,w5],[w6,w205,w4],[0x2a2a2a2a2a2a2a2a,w1,w4],[0x3232323232323232,w5,w4],[0x4c4c4c4c4c4c4c4c,w5,w4],[0x5454545454545454,w1,w4],[w50,w1,w4],[w5,0xb0b0b0b0b0b0b0b0,w1],[w5,0xc8c8c8c8c8c8c8c8,w4],[w5,w1,0xd0d0d0d0d0d0d0d0],[w5,w1,0xf2f2f2f2f2f2f2f2],[w5,w1,0xf4f4f4f4f4f4f4f4],[w5,w96,w4],[w1,0xeaeaeaeaeaeaeaea,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvH : Zr true Zch 2 ZjK := Zi (nl := 0) (nx := []) (Zb Zpf 0 []) ZjJ (Zp true Zch 1) rfl rfl (by decide +kernel)
def ZvI := Zf ZjK
set_option maxRecDepth 16384 in
lemma ZvJ : 15 = ZjK.length := rfl
set_option maxRecDepth 16384 in
def ZjL : List (List Nat) := [[w174,w5,w1,w4],[w72,w5,w1,w4],[0x2222222222222222,w5,w1,w4],[w123,w5,w1,w4],[0x4444444444444444,w5,w1,w4],[w204,w5,w1,w4],[w6,w5,w1,w4],[w49,w5,w1,w4],[w5,w16,w1,w4],[w5,w1,w205,w4],[w5,w1,w4,0xfafafafafafafafa],[w5,w1,w4,w26]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvK : Zr true Zch 3 ZjL := Zi (nl := 15) (nx := ZvI) (Zb Zpf 18 [0x73b62b2051b14310,764290]) ZjJ ZvH ZvJ rfl (by decide +kernel)
def ZvL := Zf ZjL
set_option maxRecDepth 16384 in
lemma ZvM : 12 = ZjL.length := rfl
set_option maxRecDepth 16384 in
def ZjM : List (List Nat) := [[w5,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvN : Zr true Zch 4 ZjM := Zi (nl := 12) (nx := ZvL) (Zb Zpf 12 [0x7135604a9280b]) ZjJ ZvK ZvM rfl (by decide +kernel)
def ZBE := Zf ZjM
set_option maxRecDepth 16384 in
lemma ZBF : 1 = ZjM.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zpg : ZN true ZjH Zch 5 := Zs ZjI ZvN (by decide +kernel)

def ZaY : Nat := 206042826916233948
def Zci : List Nat := [0,1,2,3]
def ZvO : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
lemma Zcj : Zw ZaY Zci ZvO = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZvP : Zc true Zci ZaY (3855,4,[0,1,3],false) := Zk (w := 0) Zcj ZjE Zvw (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvQ : Zc true Zci ZaY (43690,4,[1,2,3],false) := Zk (w := 1) Zcj Zdy ZkR (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvR : Zc true Zci ZaY (13107,5,[0,3,2],false) := Zk (w := 0) Zcj ZjI Zpg (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvS : Zc true Zci ZaY (2570,3,[1,3],false) := Zk (w := 1) Zcj ZgF ZkO (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zph : List ZA := [(3855,4,[0,1,3],false),(43690,4,[1,2,3],false),(13107,5,[0,3,2],false),(2570,3,[1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrB : ∀ p ∈ Zph, Zc true Zci ZaY p := by
  intro p hp
  simp only [Zph, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ZvP
  · exact ZvQ
  · exact ZvR
  · exact ZvS
set_option maxRecDepth 16384 in
def ZAi : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(2,[(0,0,1)]),(2,[(2,0,1)]),(2,[(2,0,1),(1,2,3)]),(2,[(1,1,2)]),(2,[(1,1,2),(0,0,3)]),(2,[(2,1,2)])]
set_option maxRecDepth 16384 in
def ZkT : ZH := (ZAi.map (ZK true Zph),[],[[]],[2,3,4,6,7,9],[0,1,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyB : ZD true Zci ZaY ZkT := Zy (Zt ZrB (by decide +kernel)) (by decide +kernel)
def ZyC : List Nat := [4,8,16,64,128,512]
def ZyD : List Nat := [1,2,32,256,1024,2048,4096,8192,16384,32768]
def ZvT := Zf ZkT.cuts
def ZvU := Zf (ZkT.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjN : ZB true Zci ZaY ZvO ZkT 10 10 1023 6 10 1024 1127000493261825 1152921504606846975 ZyC ZyD ZvT ZvU := Zv Zcj ZyB (by decide +kernel)
set_option maxRecDepth 16384 in
def Zpi : List (List Nat) := [[3,2,4,7,9,5,10,0,1,11,8,6,12,13,15,14]]
set_option maxRecDepth 16384 in
def ZjO : List (List Nat) := [[w67,w144,w1,w4,w2],[w206,w5,w1,w2,w35],[w67,w5,w1,w207,w2],[w208,w1,w4,w2],[w208,w1,w4,w2,w35],[w5,w1,w207,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvV : Zr true ZaY 4 ZjO := Zi (nl := 0) (nx := []) (Zb Zpi 7 [0x1e0b01ea2e0]) ZjN (Zp true ZaY 3) rfl rfl (by decide +kernel)
def ZvW := Zf ZjO
set_option maxRecDepth 16384 in
lemma ZvX : 6 = ZjO.length := rfl
set_option maxRecDepth 16384 in
def ZjP : List (List Nat) := [[w67,w5,w1,w4,w2],[w206,w5,w1,w4,w2],[w144,w5,w1,w4,w2],[w5,w1,w4,w2,w35]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvY : Zr true ZaY 5 ZjP := Zi (nl := 6) (nx := ZvW) (Zb Zpi 65 [0x54e03b01b70e5226,0x91e41e0550e8600,0x1e2867790440041e,0xe03322061e024e0,0x9090e03e32e02b4b,0]) ZjN ZvV ZvX rfl (by decide +kernel)
def ZvZ := Zf ZjP
set_option maxRecDepth 16384 in
lemma Zwa : 4 = ZjP.length := rfl
set_option maxRecDepth 16384 in
def ZjQ : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwb : Zr true ZaY 6 ZjQ := Zi (nl := 4) (nx := ZvZ) (Zb Zpi 15 [0x76e100681b1e03e1,38699]) ZjN ZvY Zwa rfl (by decide +kernel)
def ZBG := Zf ZjQ
set_option maxRecDepth 16384 in
lemma ZBH : 1 = ZjQ.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zpj : ZN true Zci ZaY 7 := Zs Zcj Zwb (by decide +kernel)

def ZcI : Nat := 2305916402151736
def ZgI : List Nat := [0,1,2,3,4]
def Zwc : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
lemma ZjR : Zw ZcI ZgI Zwc = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zwd : Zc true ZgI ZcI (65535,7,[0,2,3,1],false) := Zk (w := 0) ZjR Zcj Zpj (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zpk : List ZA := [(65535,7,[0,2,3,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrC : ∀ p ∈ Zpk, Zc true ZgI ZcI p := by
  intro p hp
  simp only [Zpk, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zwd
set_option maxRecDepth 16384 in
def ZAj : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZkU : ZH := (ZAj.map (ZK true Zpk),[],[[]],[3,4,5,8,12,13,19],[0,1,2,6,7,9,10,11,14,15,16,17,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyE : ZD true ZgI ZcI ZkU := Zy (Zt ZrC (by decide +kernel)) (by decide +kernel)
def ZyF : List Nat := [8,16,32,256,4096,8192,524288]
def ZyG : List Nat := [1,2,4,64,128,512,1024,2048,16384,32768,65536,131072,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def Zwe := Zf ZkU.cuts
def Zwf := Zf (ZkU.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwg : ZB true ZgI ZcI Zwc ZkU 1 1 33554431 7 25 33554432 (ofL [1125899940397057,1099511660544,1073741856]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) ZyF ZyG Zwe Zwf := Zv ZjR ZyE (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAk : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZjS : List (List Nat) := [[w5,w1,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwh : Zr true ZcI 7 ZjS := Zi (nl := 0) (nx := []) (Zb ZAk 2 [118752]) Zwg (Zp true ZcI 6) rfl rfl (by decide +kernel)
def ZBI := Zf ZjS
set_option maxRecDepth 16384 in
lemma ZBJ : 1 = ZjS.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwi : ZN true ZgI ZcI 8 := Zs ZjR Zwh (by decide +kernel)

def Zdz : Nat := 12154274953883855020
def ZjT : List Nat := [0,1,2,3]
def Zwj : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
lemma Zpl : Zw Zdz ZjT Zwj = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zwk : List ZA := []
lemma ZrD : ∀ p ∈ Zwk, Zc true ZjT Zdz p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZAl : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZkV : ZH := (ZAl.map (ZK true Zwk),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyH : ZD true ZjT Zdz ZkV := Zy (Zt ZrD (by decide +kernel)) (by decide +kernel)
def ZyI : List Nat := [4,8,32,128,2048,8192,32768]
def ZyJ : List Nat := [1,2,16,64,256,512,1024,4096,16384]
def Zwl := Zf ZkV.cuts
def Zwm := Zf (ZkV.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwn : ZB true ZjT Zdz Zwj ZkV 0 0 511 7 9 512 18049651735527937 9223372036854775807 ZyI ZyJ Zwl Zwm := Zv Zpl ZyH (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAm : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZjU : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwo : Zr true Zdz 3 ZjU := Zi (nl := 0) (nx := []) (Zb ZAm 0 []) Zwn (Zp true Zdz 2) rfl rfl (by decide +kernel)
def ZBK := Zf ZjU
set_option maxRecDepth 16384 in
lemma ZBL : 1 = ZjU.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAn : ZN true ZjT Zdz 4 := Zs Zpl Zwo (by decide +kernel)

def ZdA : Nat := 646839366466537722
def ZjV : List Nat := [0,1,2,3]
def Zwp : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
lemma Zpm : Zw ZdA ZjV Zwp = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zwq : List ZA := []
lemma ZrE : ∀ p ∈ Zwq, Zc true ZjV ZdA p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZAo : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZkW : ZH := (ZAo.map (ZK true Zwq),[],[[]],[1,3,4,5,6,7,11],[0,2,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyK : ZD true ZjV ZdA ZkW := Zy (Zt ZrE (by decide +kernel)) (by decide +kernel)
def ZyL : List Nat := [2,8,16,32,64,128,2048]
def ZyM : List Nat := [1,4,256,512,1024,4096,8192,16384,32768]
def Zwr := Zf ZkW.cuts
def Zws := Zf (ZkW.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwt : ZB true ZjV ZdA Zwp ZkW 0 0 511 7 9 512 18049651735527937 9223372036854775807 ZyL ZyM Zwr Zws := Zv Zpm ZyK (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAp : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZjW : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwu : Zr true ZdA 3 ZjW := Zi (nl := 0) (nx := []) (Zb ZAp 0 []) Zwt (Zp true ZdA 2) rfl rfl (by decide +kernel)
def ZBM := Zf ZjW
set_option maxRecDepth 16384 in
lemma ZBN : 1 = ZjW.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAq : ZN true ZjV ZdA 4 := Zs Zpm Zwu (by decide +kernel)

def ZdB : Nat := 3327647950551526958
def ZjX : List Nat := [0,1,2]
def Zwv : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
lemma Zad : Zw ZdB ZjX Zwv = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zww : List ZA := []
lemma ZrF : ∀ p ∈ Zww, Zc true ZjX ZdB p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZAr : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZkX : ZH := (ZAr.map (ZK true Zww),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyN : ZD true ZjX ZdB ZkX := Zy (Zt ZrF (by decide +kernel)) (by decide +kernel)
def ZyO : List Nat := [2,4,8,32]
def ZyP : List Nat := [1,16,64,128]
def Zwx := Zf ZkX.cuts
def Zwy := Zf (ZkX.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwz : ZB true ZjX ZdB Zwv ZkX 0 0 15 4 4 16 4369 65535 ZyO ZyP Zwx Zwy := Zv Zad ZyN (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAs : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZjY : List (List Nat) := [[w5,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwA : Zr true ZdB 2 ZjY := Zi (nl := 0) (nx := []) (Zb ZAs 0 []) Zwz (Zp true ZdB 1) rfl rfl (by decide +kernel)
def ZBO := Zf ZjY
set_option maxRecDepth 16384 in
lemma ZBP : 1 = ZjY.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zaj : ZN true ZjX ZdB 3 := Zs Zad ZwA (by decide +kernel)

def ZcJ : Nat := 646276407923050744
def ZgJ : List Nat := [0,1,2,3]
def ZwB : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
lemma ZkY : Zw ZcJ ZgJ ZwB = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZwC : Zc true ZgJ ZcJ (52428,3,[0,2,3],false) := Zk (w := 2) ZkY Zad Zaj (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zpn : List ZA := [(52428,3,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrG : ∀ p ∈ Zpn, Zc true ZgJ ZcJ p := by
  intro p hp
  simp only [Zpn, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZwC
set_option maxRecDepth 16384 in
def ZAt : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZkZ : ZH := (ZAt.map (ZK true Zpn),[],[[]],[3,4,5,6,7,11],[0,1,2,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyQ : ZD true ZgJ ZcJ ZkZ := Zy (Zt ZrG (by decide +kernel)) (by decide +kernel)
def ZyR : List Nat := [8,16,32,64,128,2048]
def ZyS : List Nat := [1,2,4,256,512,1024,4096,8192,16384,32768]
def ZwD := Zf ZkZ.cuts
def ZwE := Zf (ZkZ.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwF : ZB true ZgJ ZcJ ZwB ZkZ 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 ZyR ZyS ZwD ZwE := Zv ZkY ZyQ (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAu : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZjZ : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwG : Zr true ZcJ 3 ZjZ := Zi (nl := 0) (nx := []) (Zb ZAu 1 [0]) ZwF (Zp true ZcJ 2) rfl rfl (by decide +kernel)
def ZBQ := Zf ZjZ
set_option maxRecDepth 16384 in
lemma ZBR : 1 = ZjZ.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAv : ZN true ZgJ ZcJ 4 := Zs ZkY ZwG (by decide +kernel)

def Zck : Nat := 9852337469565601978
def ZdT : List Nat := [0,1,2,3]
def Zqu : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
lemma Zla : Zw Zck ZdT Zqu = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zqv : List ZA := []
lemma Zpo : ∀ p ∈ Zqv, Zc true ZdT Zck p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZyT : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Ziv : ZH := (ZyT.map (ZK true Zqv),[],[[]],[1,3,4,5,7,11,15],[0,2,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwH : ZD true ZdT Zck Ziv := Zy (Zt Zpo (by decide +kernel)) (by decide +kernel)
def ZwI : List Nat := [2,8,16,32,128,2048,32768]
def ZwJ : List Nat := [1,4,64,256,512,1024,4096,8192,16384]
def ZrH := Zf Ziv.cuts
def ZrI := Zf (Ziv.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrJ : ZB true ZdT Zck Zqu Ziv 0 0 511 7 9 512 18049651735527937 9223372036854775807 ZwI ZwJ ZrH ZrI := Zv Zla ZwH (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyU : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgK : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrK : Zr true Zck 3 ZgK := Zi (nl := 0) (nx := []) (Zb ZyU 0 []) ZrJ (Zp true Zck 2) rfl rfl (by decide +kernel)
def ZAw := Zf ZgK
set_option maxRecDepth 16384 in
lemma ZAx : 1 = ZgK.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyV : ZN true ZdT Zck 4 := Zs Zla ZrK (by decide +kernel)

def ZbD : Nat := 1080317444951510782
def ZcO : List Nat := [0,1,2,3]
def Zqw : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
lemma Ziw : Zw ZbD ZcO Zqw = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZrL : Zc true ZcO ZbD (13107,3,[0,2,3],false) := Zk (w := 0) Ziw Zad Zaj (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlb : List ZA := [(13107,3,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zpp : ∀ p ∈ Zlb, Zc true ZcO ZbD p := by
  intro p hp
  simp only [Zlb, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZrL
set_option maxRecDepth 16384 in
def ZyW : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zix : ZH := (ZyW.map (ZK true Zlb),[],[[]],[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwK : ZD true ZcO ZbD Zix := Zy (Zt Zpp (by decide +kernel)) (by decide +kernel)
def ZwL : List Nat := [2,4,8,16,32,64,128,512,1024,2048]
def ZwM : List Nat := [1,256,4096,8192,16384,32768]
def ZrM := Zf Zix.cuts
def ZrN := Zf (Zix.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrO : ZB true ZcO ZbD Zqw Zix 1 1 63 10 6 64 18300341342965825 1152921504606846975 ZwL ZwM ZrM ZrN := Zv Ziw ZwK (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyX : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgL : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrP : Zr true ZbD 3 ZgL := Zi (nl := 0) (nx := []) (Zb ZyX 1 [0]) ZrO (Zp true ZbD 2) rfl rfl (by decide +kernel)
def ZAy := Zf ZgL
set_option maxRecDepth 16384 in
lemma ZAz : 1 = ZgL.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyY : ZN true ZcO ZbD 4 := Zs Ziw ZrP (by decide +kernel)

def Zcl : Nat := 17220338886723170042
def ZdU : List Nat := [0,1,2,3]
def Zqx : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
lemma Zlc : Zw Zcl ZdU Zqx = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zqy : List ZA := []
lemma Zpq : ∀ p ∈ Zqy, Zc true ZdU Zcl p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZyZ : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Ziy : ZH := (ZyZ.map (ZK true Zqy),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwN : ZD true ZdU Zcl Ziy := Zy (Zt Zpq (by decide +kernel)) (by decide +kernel)
def ZwO : List Nat := [2,8,16,32,64,128,512,1024,2048,8192,16384,32768]
def ZwP : List Nat := [1,4,256,4096]
def ZrQ := Zf Ziy.cuts
def ZrR := Zf (Ziy.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrS : ZB true ZdU Zcl Zqx Ziy 0 0 15 12 4 16 18764998447377 281474976710655 ZwO ZwP ZrQ ZrR := Zv Zlc ZwN (by decide +kernel)
set_option maxRecDepth 16384 in
def Zza : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgM : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrT : Zr true Zcl 3 ZgM := Zi (nl := 0) (nx := []) (Zb Zza 0 []) ZrS (Zp true Zcl 2) rfl rfl (by decide +kernel)
def ZAA := Zf ZgM
set_option maxRecDepth 16384 in
lemma ZAB : 1 = ZgM.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzb : ZN true ZdU Zcl 4 := Zs Zlc ZrT (by decide +kernel)

def Zcm : Nat := 12442509728149187756
def ZdV : List Nat := [0,1,2]
def Zqz : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
lemma Zcn : Zw Zcm ZdV Zqz = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZqA : List ZA := []
lemma Zpr : ∀ p ∈ ZqA, Zc true ZdV Zcm p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def Zzc : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Ziz : ZH := (Zzc.map (ZK true ZqA),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwQ : ZD true ZdV Zcm Ziz := Zy (Zt Zpr (by decide +kernel)) (by decide +kernel)
def ZwR : List Nat := [4,8,32,128]
def ZwS : List Nat := [1,2,16,64]
def ZrU := Zf Ziz.cuts
def ZrV := Zf (Ziz.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrW : ZB true ZdV Zcm Zqz Ziz 0 0 15 4 4 16 4369 65535 ZwR ZwS ZrU ZrV := Zv Zcn ZwQ (by decide +kernel)
set_option maxRecDepth 16384 in
def Zzd : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgN : List (List Nat) := [[w5,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrX : Zr true Zcm 2 ZgN := Zi (nl := 0) (nx := []) (Zb Zzd 0 []) ZrW (Zp true Zcm 1) rfl rfl (by decide +kernel)
def ZAC := Zf ZgN
set_option maxRecDepth 16384 in
lemma ZAD : 1 = ZgN.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZdW : ZN true ZdV Zcm 3 := Zs Zcn ZrX (by decide +kernel)

def Zag : Nat := 47568910297923500
def Zas : List Nat := [0,1,2,3,4]
def ZqB : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
lemma ZaD : Zw Zag Zas ZqB = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZrY : Zc true Zas Zag (16711935,4,[0,1,2,4],false) := Zk (w := 0) ZaD Zpl ZAn (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrZ : Zc true Zas Zag (252645135,4,[1,0,3,4],false) := Zk (w := 0) ZaD Zpm ZAq (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsa : Zc true Zas Zag (858993459,4,[0,2,3,4],false) := Zk (w := 0) ZaD ZkY ZAv (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsb : Zc true Zas Zag (3435973836,4,[4,3,2,0],true) := Zk (w := 2) ZaD Zla ZyV (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsc : Zc true Zas Zag (2863311530,4,[1,2,3,4],false) := Zk (w := 1) ZaD Ziw ZyY (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsd : Zc true Zas Zag (808464432,3,[0,3,4],false) := Zk (w := 4) ZaD Zad Zaj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zse : Zc true Zas Zag (168430090,3,[1,3,4],false) := Zk (w := 1) ZaD Zad Zaj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsf : Zc true Zas Zag (65535,4,[3,0,1,2],false) := Zk (w := 0) ZaD Zlc Zzb (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsg : Zc true Zas Zag (255,3,[0,1,2],false) := Zk (w := 0) ZaD Zcn ZdW (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zld : List ZA := [(16711935,4,[0,1,2,4],false),(252645135,4,[1,0,3,4],false),(858993459,4,[0,2,3,4],false),(3435973836,4,[4,3,2,0],true),(2863311530,4,[1,2,3,4],false),(808464432,3,[0,3,4],false),(168430090,3,[1,3,4],false),(65535,4,[3,0,1,2],false),(255,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zps : ∀ p ∈ Zld, Zc true Zas Zag p := by
  intro p hp
  simp only [Zld, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ZrY
  · exact ZrZ
  · exact Zsa
  · exact Zsb
  · exact Zsc
  · exact Zsd
  · exact Zse
  · exact Zsf
  · exact Zsg
set_option maxRecDepth 16384 in
def Zze : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[])]
set_option maxRecDepth 16384 in
def ZiA : ZH := (Zze.map (ZK true Zld),[],[[]],[2,3,5,7,8,9,10,11,12,13,14,15,19,21,23],[0,1,4,6,16,17,18,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwT : ZD true Zas Zag ZiA := Zy (Zt Zps (by decide +kernel)) (by decide +kernel)
def ZwU : List Nat := [4,8,32,128,256,512,1024,2048,4096,8192,16384,32768,524288,2097152,8388608]
def ZwV : List Nat := [1,2,16,64,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def Zsh := Zf ZiA.cuts
def Zsi := Zf (ZiA.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZcP : ZB true Zas Zag ZqB ZiA 9 9 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) ZwU ZwV Zsh Zsi := Zv ZaD ZwT (by decide +kernel)
set_option maxRecDepth 16384 in
def ZiB : List (List Nat) := [[5,0,8,6,1,3,4,9,2,10,13,11,14,12,7,18],[16,17,15]]
set_option maxRecDepth 16384 in
def ZgO : List (List Nat) := [[w67,w4,w209,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsj : Zr true Zag 3 ZgO := Zi (nl := 0) (nx := []) (Zb ZiB 0 []) ZcP (Zp true Zag 2) rfl rfl (by decide +kernel)
def Zsk := Zf ZgO
set_option maxRecDepth 16384 in
lemma Zsl : 1 = ZgO.length := rfl
set_option maxRecDepth 16384 in
def ZgP : List (List Nat) := [[w67,w72,w4,w2,w0],[w67,w4,w26,w2,w0],[w67,w1,w4,w2,w175],[0xfc00fc00fc00fc,w5,w4,w2,w0],[w5,w1,w4,w2,w175],[w5,w4,w2,w209,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsm : Zr true Zag 4 ZgP := Zi (nl := 1) (nx := Zsk) (Zb ZiB 4 [1799]) ZcP Zsj Zsl rfl (by decide +kernel)
def Zsn := Zf ZgP
set_option maxRecDepth 16384 in
lemma Zso : 6 = ZgP.length := rfl
set_option maxRecDepth 16384 in
def ZgQ : List (List Nat) := [[0xaaaa0000aaaa,w5,w1,w4,w2,w0],[w67,w5,w1,w4,w2,w0],[w67,w1,w4,w2,w0],[w210,w5,w4,w2,w0],[0xf000f000f000f0,w5,w1,w2,w0],[w72,w5,w4,w2,w0],[w5,w1,w2,w35,w0],[w5,w4,w26,w2,w0],[w5,w4,w2,w22,w0],[w1,w4,w2,0xffaaffaaffaaffaa,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsp : Zr true Zag 5 ZgQ := Zi (nl := 6) (nx := Zsn) (Zb ZiB 60 [0xe03e27920b0e63ba,0xe10e310e42e10,0x44001e14070e301b,0x12b04040e0930033,0x62e133551e01e]) ZcP Zsm Zso rfl (by decide +kernel)
def Zsq := Zf ZgQ
set_option maxRecDepth 16384 in
lemma Zsr : 10 = ZgQ.length := rfl
set_option maxRecDepth 16384 in
def ZgR : List (List Nat) := [[w5,w1,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zss : Zr true Zag 6 ZgR := Zi (nl := 10) (nx := Zsq) (Zb ZiB 42 [0x6220b94b612e3558,0xb86b5001b85b5337,0x4022a47b02285222,738]) ZcP Zsp Zsr rfl (by decide +kernel)
def ZAE := Zf ZgR
set_option maxRecDepth 16384 in
lemma ZAF : 1 = ZgR.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqC : ZN true Zas Zag 7 := Zs ZaD Zss (by decide +kernel)

def ZbE : Nat := 3237011625050123500
def ZcQ : List Nat := [0,1,2,3]
def ZqD : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
lemma ZdX : Zw ZbE ZcQ ZqD = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zst : Zc true ZcQ ZbE (65280,4,[0,1,2],false) := Zk (w := 8) ZdX ZjE Zvw (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zle : List ZA := [(65280,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zpt : ∀ p ∈ Zle, Zc true ZcQ ZbE p := by
  intro p hp
  simp only [Zle, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zst
set_option maxRecDepth 16384 in
def Zzf : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiC : ZH := (Zzf.map (ZK true Zle),[],[[]],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwW : ZD true ZcQ ZbE ZiC := Zy (Zt Zpt (by decide +kernel)) (by decide +kernel)
def ZwX : List Nat := [4,8,32,64,128,1024,2048,8192]
def ZwY : List Nat := [1,2,16,256,512,4096,16384,32768]
def Zsu := Zf ZiC.cuts
def Zsv := Zf (ZiC.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsw : ZB true ZcQ ZbE ZqD ZiC 1 1 255 8 8 256 72340172838076673 18446744073709551615 ZwX ZwY Zsu Zsv := Zv ZdX ZwW (by decide +kernel)
set_option maxRecDepth 16384 in
def Zzg : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgS : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsx : Zr true ZbE 4 ZgS := Zi (nl := 0) (nx := []) (Zb Zzg 2 [1504]) Zsw (Zp true ZbE 3) rfl rfl (by decide +kernel)
def ZAG := Zf ZgS
set_option maxRecDepth 16384 in
lemma ZAH : 1 = ZgS.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqE : ZN true ZcQ ZbE 5 := Zs ZdX Zsx (by decide +kernel)

def ZbF : Nat := 17883041233864840
def ZcR : List Nat := [0,1,2,3,4]
def ZqF : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,18,22),(3,16,24),(4,0,16)]
set_option maxHeartbeats 0 in
lemma ZdY : Zw ZbF ZcR ZqF = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zsy : Zc true ZcR ZbF (16711935,5,[0,4,1,2],false) := Zk (w := 0) ZdY ZdX ZqE (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlf : List ZA := [(16711935,5,[0,4,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zpu : ∀ p ∈ Zlf, Zc true ZcR ZbF p := by
  intro p hp
  simp only [Zlf, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zsy
set_option maxRecDepth 16384 in
def Zzh : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiD : ZH := (Zzh.map (ZK true Zlf),[],[[]],[3,7,11,15,16,17,18,19,20,21],[0,1,2,4,5,6,8,9,10,12,13,14,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwZ : ZD true ZcR ZbF ZiD := Zy (Zt Zpu (by decide +kernel)) (by decide +kernel)
def Zxa : List Nat := [8,128,2048,32768,65536,131072,262144,524288,1048576,2097152]
def Zxb : List Nat := [1,2,4,16,32,64,256,512,1024,4096,8192,16384,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def Zsz := Zf ZiD.cuts
def ZsA := Zf (ZiD.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsB : ZB true ZcR ZbF ZqF ZiD 1 1 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) Zxa Zxb Zsz ZsA := Zv ZdY ZwZ (by decide +kernel)
set_option maxRecDepth 16384 in
def Zzi : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgT : List (List Nat) := [[w5,w1,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsC : Zr true ZbF 5 ZgT := Zi (nl := 0) (nx := []) (Zb Zzi 2 [2528]) ZsB (Zp true ZbF 4) rfl rfl (by decide +kernel)
def ZAI := Zf ZgT
set_option maxRecDepth 16384 in
lemma ZAJ : 1 = ZgT.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqG : ZN true ZcR ZbF 6 := Zs ZdY ZsC (by decide +kernel)

def ZbG : Nat := 206319903846498012
def ZcS : List Nat := [0,1,2,3,4]
def ZqH : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,0,4),(3,1,9),(4,10,26)]
set_option maxHeartbeats 0 in
lemma ZdZ : Zw ZbG ZcS ZqH = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZsD : Zc true ZcS ZbG (4294901760,7,[0,1,2,3],false) := Zk (w := 16) ZdZ Zcj Zpj (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlg : List ZA := [(4294901760,7,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zpv : ∀ p ∈ Zlg, Zc true ZcS ZbG p := by
  intro p hp
  simp only [Zlg, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZsD
set_option maxRecDepth 16384 in
def Zzj : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiE : ZH := (Zzj.map (ZK true Zlg),[],[[]],[2,3,4,6,7,9,10,11,12,13,14,15,18,19,20,22,23,25],[0,1,5,8,16,17,21,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxc : ZD true ZcS ZbG ZiE := Zy (Zt Zpv (by decide +kernel)) (by decide +kernel)
def Zxd : List Nat := [4,8,16,64,128,512,1024,2048,4096,8192,16384,32768,262144,524288,1048576,4194304,8388608,33554432]
def Zxe : List Nat := [1,2,32,256,65536,131072,2097152,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def ZsE := Zf ZiE.cuts
def ZsF := Zf (ZiE.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsG : ZB true ZcS ZbG ZqH ZiE 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) Zxd Zxe ZsE ZsF := Zv ZdZ Zxc (by decide +kernel)
set_option maxRecDepth 16384 in
def Zzk : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgU : List (List Nat) := [[w5,w1,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsH : Zr true ZbG 7 ZgU := Zi (nl := 0) (nx := []) (Zb Zzk 2 [118752]) ZsG (Zp true ZbG 6) rfl rfl (by decide +kernel)
def ZAK := Zf ZgU
set_option maxRecDepth 16384 in
lemma ZAL : 1 = ZgU.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqI : ZN true ZcS ZbG 8 := Zs ZdZ ZsH (by decide +kernel)

def ZbH : Nat := 1943895850660535034
def ZcT : List Nat := [0,1,2,3]
def ZqJ : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
lemma ZcU : Zw ZbH ZcT ZqJ = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZsI : Zc true ZcT ZbH (65280,4,[0,1,2],false) := Zk (w := 8) ZcU Zdy ZkR (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlh : List ZA := [(65280,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zpw : ∀ p ∈ Zlh, Zc true ZcT ZbH p := by
  intro p hp
  simp only [Zlh, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZsI
set_option maxRecDepth 16384 in
def Zzl : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiF : ZH := (Zzl.map (ZK true Zlh),[],[[]],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxf : ZD true ZcT ZbH ZiF := Zy (Zt Zpw (by decide +kernel)) (by decide +kernel)
def Zxg : List Nat := [2,8,16,32,64,128,512,2048,4096]
def Zxh : List Nat := [1,4,256,1024,8192,16384,32768]
def ZsJ := Zf ZiF.cuts
def ZsK := Zf (ZiF.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsL : ZB true ZcT ZbH ZqJ ZiF 1 1 127 9 7 128 72624976668147841 9223372036854775807 Zxg Zxh ZsJ ZsK := Zv ZcU Zxf (by decide +kernel)
set_option maxRecDepth 16384 in
def Zzm : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgV : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsM : Zr true ZbH 4 ZgV := Zi (nl := 0) (nx := []) (Zb Zzm 2 [1504]) ZsL (Zp true ZbH 3) rfl rfl (by decide +kernel)
def ZAM := Zf ZgV
set_option maxRecDepth 16384 in
lemma ZAN : 1 = ZgV.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zli : ZN true ZcT ZbH 5 := Zs ZcU ZsM (by decide +kernel)

def Zco : Nat := 182961526633267850
def Zea : List Nat := [0,1,2,3]
def ZqK : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
lemma ZiG : Zw Zco Zea ZqK = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZqL : List ZA := []
lemma Zpx : ∀ p ∈ ZqL, Zc true Zea Zco p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def Zzn : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZiH : ZH := (Zzn.map (ZK true ZqL),[],[[]],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxi : ZD true Zea Zco ZiH := Zy (Zt Zpx (by decide +kernel)) (by decide +kernel)
def Zxj : List Nat := [2,8,128,512]
def Zxk : List Nat := [1,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def ZsN := Zf ZiH.cuts
def ZsO := Zf (ZiH.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsP : ZB true Zea Zco ZqK ZiH 0 0 4095 4 12 4096 68736258049 281474976710655 Zxj Zxk ZsN ZsO := Zv ZiG Zxi (by decide +kernel)
set_option maxRecDepth 16384 in
def Zzo : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgW : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsQ : Zr true Zco 3 ZgW := Zi (nl := 0) (nx := []) (Zb Zzo 0 []) ZsP (Zp true Zco 2) rfl rfl (by decide +kernel)
def ZAO := Zf ZgW
set_option maxRecDepth 16384 in
lemma ZAP : 1 = ZgW.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqM : ZN true Zea Zco 4 := Zs ZiG ZsQ (by decide +kernel)

def Zcp : Nat := 12948046500200494
def Zeb : List Nat := [0,1,2,3]
def ZqN : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
lemma Zcq : Zw Zcp Zeb ZqN = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZqO : List ZA := []
lemma Zpy : ∀ p ∈ ZqO, Zc true Zeb Zcp p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def Zzp : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZiI : ZH := (Zzp.map (ZK true ZqO),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxl : ZD true Zeb Zcp ZiI := Zy (Zt Zpy (by decide +kernel)) (by decide +kernel)
def Zxm : List Nat := [2,4,8,32]
def Zxn : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def ZsR := Zf ZiI.cuts
def ZsS := Zf (ZiI.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsT : ZB true Zeb Zcp ZqN ZiI 0 0 4095 4 12 4096 68736258049 281474976710655 Zxm Zxn ZsR ZsS := Zv Zcq Zxl (by decide +kernel)
set_option maxRecDepth 16384 in
def Zzq : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgX : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsU : Zr true Zcp 3 ZgX := Zi (nl := 0) (nx := []) (Zb Zzq 0 []) ZsT (Zp true Zcp 2) rfl rfl (by decide +kernel)
def ZAQ := Zf ZgX
set_option maxRecDepth 16384 in
lemma ZAR : 1 = ZgX.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zec : ZN true Zeb Zcp 4 := Zs Zcq ZsU (by decide +kernel)

def Zbr : Nat := 2307849137435386
def Zcr : List Nat := [0,1,2,3,4]
def ZqP : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,3,11),(4,1,17)]
set_option maxHeartbeats 0 in
lemma ZcV : Zw Zbr Zcr ZqP = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZsV : Zc true Zcr Zbr (252645135,4,[0,1,4,3],false) := Zk (w := 0) ZcV ZiG ZqM (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZsW : Zc true Zcr Zbr (3435973836,4,[0,2,4,3],false) := Zk (w := 2) ZcV Zcq Zec (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlj : List ZA := [(252645135,4,[0,1,4,3],false),(3435973836,4,[0,2,4,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zpz : ∀ p ∈ Zlj, Zc true Zcr Zbr p := by
  intro p hp
  simp only [Zlj, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ZsV
  · exact ZsW
set_option maxRecDepth 16384 in
def Zzr : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
set_option maxRecDepth 16384 in
def ZiJ : ZH := (Zzr.map (ZK true Zlj),[],[[]],[1,3,4,5,6,7,9,12,13,19],[0,2,8,10,11,14,15,16,17,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxo : ZD true Zcr Zbr ZiJ := Zy (Zt Zpz (by decide +kernel)) (by decide +kernel)
def Zxp : List Nat := [2,8,16,32,64,128,512,4096,8192,524288]
def Zxq : List Nat := [1,4,256,1024,2048,16384,32768,65536,131072,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def ZsX := Zf ZiJ.cuts
def ZsY := Zf (ZiJ.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsZ : ZB true Zcr Zbr ZqP ZiJ 2 2 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) Zxp Zxq ZsX ZsY := Zv ZcV Zxo (by decide +kernel)
set_option maxRecDepth 16384 in
def Zzs : List (List Nat) := [[0,1]]
set_option maxRecDepth 16384 in
def ZgY : List (List Nat) := [[w5,w1,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zta : Zr true Zbr 5 ZgY := Zi (nl := 0) (nx := []) (Zb Zzs 4 [4352]) ZsZ (Zp true Zbr 4) rfl rfl (by decide +kernel)
def ZAS := Zf ZgY
set_option maxRecDepth 16384 in
lemma ZAT : 1 = ZgY.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqQ : ZN true Zcr Zbr 6 := Zs ZcV Zta (by decide +kernel)

def ZbI : Nat := 110339874523447688
def ZcW : List Nat := [0,1,2,3]
def ZqR : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
lemma Zed : Zw ZbI ZcW ZqR = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Ztb : Zc true ZcW ZbI (3855,5,[0,1,3],false) := Zk (w := 0) Zed ZjI Zpg (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlk : List ZA := [(3855,5,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpA : ∀ p ∈ Zlk, Zc true ZcW ZbI p := by
  intro p hp
  simp only [Zlk, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Ztb
set_option maxRecDepth 16384 in
def Zzt : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiK : ZH := (Zzt.map (ZK true Zlk),[],[[]],[3,7,8],[0,1,2,4,5,6,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxr : ZD true ZcW ZbI ZiK := Zy (Zt ZpA (by decide +kernel)) (by decide +kernel)
def Zxs : List Nat := [8,128,256]
def Zxt : List Nat := [1,2,4,16,32,64,512,1024,2048,4096,8192,16384,32768]
def Ztc := Zf ZiK.cuts
def Ztd := Zf (ZiK.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zte : ZB true ZcW ZbI ZqR ZiK 1 1 8191 3 13 8192 67117057 549755813887 Zxs Zxt Ztc Ztd := Zv Zed Zxr (by decide +kernel)
set_option maxRecDepth 16384 in
def Zzu : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgZ : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztf : Zr true ZbI 5 ZgZ := Zi (nl := 0) (nx := []) (Zb Zzu 2 [53216]) Zte (Zp true ZbI 4) rfl rfl (by decide +kernel)
def ZAU := Zf ZgZ
set_option maxRecDepth 16384 in
lemma ZAV : 1 = ZgZ.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqS : ZN true ZcW ZbI 6 := Zs Zed Ztf (by decide +kernel)

def ZbJ : Nat := 110526791500213128
def ZcX : List Nat := [0,1,2,3,4]
def ZqT : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,8,12),(3,0,8),(4,9,25)]
set_option maxHeartbeats 0 in
lemma Zee : Zw ZbJ ZcX ZqT = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Ztg : Zc true ZcX ZbJ (4294901760,6,[0,1,2,3],false) := Zk (w := 16) Zee Zed ZqS (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zll : List ZA := [(4294901760,6,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpB : ∀ p ∈ Zll, Zc true ZcX ZbJ p := by
  intro p hp
  simp only [Zll, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Ztg
set_option maxRecDepth 16384 in
def Zzv : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiL : ZH := (Zzv.map (ZK true Zll),[],[[]],[3,7,8,9,11,13,15,19,23,24],[0,1,2,4,5,6,10,12,14,16,17,18,20,21,22,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxu : ZD true ZcX ZbJ ZiL := Zy (Zt ZpB (by decide +kernel)) (by decide +kernel)
def Zxv : List Nat := [8,128,256,512,2048,8192,32768,524288,8388608,16777216]
def Zxw : List Nat := [1,2,4,16,32,64,1024,4096,16384,65536,131072,262144,1048576,2097152,4194304,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def Zth := Zf ZiL.cuts
def Zti := Zf (ZiL.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztj : ZB true ZcX ZbJ ZqT ZiL 1 1 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) Zxv Zxw Zth Zti := Zv Zee Zxu (by decide +kernel)
set_option maxRecDepth 16384 in
def Zzw : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zha : List (List Nat) := [[w5,w1,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztk : Zr true ZbJ 6 Zha := Zi (nl := 0) (nx := []) (Zb Zzw 2 [135136]) Ztj (Zp true ZbJ 5) rfl rfl (by decide +kernel)
def ZAW := Zf Zha
set_option maxRecDepth 16384 in
lemma ZAX : 1 = Zha.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqU : ZN true ZcX ZbJ 7 := Zs Zee Ztk (by decide +kernel)

def ZbK : Nat := 7957419012188434030
def ZcY : List Nat := [0,1,2]
def ZqV : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
lemma Zef : Zw ZbK ZcY ZqV = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Ztl : Zc true ZcY ZbK (240,3,[0,1],false) := Zk (w := 4) Zef ZgF ZkO (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlm : List ZA := [(240,3,[0,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpC : ∀ p ∈ Zlm, Zc true ZcY ZbK p := by
  intro p hp
  simp only [Zlm, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Ztl
set_option maxRecDepth 16384 in
def Zzx : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiM : ZH := (Zzx.map (ZK true Zlm),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxx : ZD true ZcY ZbK ZiM := Zy (Zt ZpC (by decide +kernel)) (by decide +kernel)
def Zxy : List Nat := [2,4,8,32,64]
def Zxz : List Nat := [1,16,128]
def Ztm := Zf ZiM.cuts
def Ztn := Zf (ZiM.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zto : ZB true ZcY ZbK ZqV ZiM 1 1 7 5 3 8 4681 32767 Zxy Zxz Ztm Ztn := Zv Zef Zxx (by decide +kernel)
set_option maxRecDepth 16384 in
def Zzy : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhb : List (List Nat) := [[w5,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztp : Zr true ZbK 3 Zhb := Zi (nl := 0) (nx := []) (Zb Zzy 2 [480]) Zto (Zp true ZbK 2) rfl rfl (by decide +kernel)
def ZAY := Zf Zhb
set_option maxRecDepth 16384 in
lemma ZAZ : 1 = Zhb.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqW : ZN true ZcY ZbK 4 := Zs Zef Ztp (by decide +kernel)

def ZbL : Nat := 552262331160725418
def ZcZ : List Nat := [0,1,2,3]
def ZqX : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
lemma Zeg : Zw ZbL ZcZ ZqX = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Ztq : Zc true ZcZ ZbL (3855,4,[0,3,1],false) := Zk (w := 0) Zeg Zef ZqW (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zln : List ZA := [(3855,4,[0,3,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpD : ∀ p ∈ Zln, Zc true ZcZ ZbL p := by
  intro p hp
  simp only [Zln, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Ztq
set_option maxRecDepth 16384 in
def Zzz : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiN : ZH := (Zzz.map (ZK true Zln),[],[[]],[1,3,5,7,8,9,10],[0,2,4,6,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxA : ZD true ZcZ ZbL ZiN := Zy (Zt ZpD (by decide +kernel)) (by decide +kernel)
def ZxB : List Nat := [2,8,32,128,256,512,1024]
def ZxC : List Nat := [1,4,16,64,2048,4096,8192,16384,32768]
def Ztr := Zf ZiN.cuts
def Zts := Zf (ZiN.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztt : ZB true ZcZ ZbL ZqX ZiN 1 1 511 7 9 512 18049651735527937 9223372036854775807 ZxB ZxC Ztr Zts := Zv Zeg ZxA (by decide +kernel)
set_option maxRecDepth 16384 in
def ZzA : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhc : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztu : Zr true ZbL 4 Zhc := Zi (nl := 0) (nx := []) (Zb ZzA 2 [1504]) Ztt (Zp true ZbL 3) rfl rfl (by decide +kernel)
def ZBa := Zf Zhc
set_option maxRecDepth 16384 in
lemma ZBb : 1 = Zhc.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqY : ZN true ZcZ ZbL 5 := Zs Zeg Ztu (by decide +kernel)

def Zbc : Nat := 166072770328658510
def Zcs : List Nat := [0,1,2,3]
def ZqZ : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
lemma ZbM : Zw Zbc Zcs ZqZ = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Ztv : Zc true Zcs Zbc (3855,3,[0,1,3],false) := Zk (w := 0) ZbM Zad Zaj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztw : Zc true Zcs Zbc (255,3,[1,0,2],false) := Zk (w := 0) ZbM Zad Zaj (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlo : List ZA := [(3855,3,[0,1,3],false),(255,3,[1,0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpE : ∀ p ∈ Zlo, Zc true Zcs Zbc p := by
  intro p hp
  simp only [Zlo, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact Ztv
  · exact Ztw
set_option maxRecDepth 16384 in
def ZzB : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
set_option maxRecDepth 16384 in
def ZiO : ZH := (ZzB.map (ZK true Zlo),[],[[]],[1,2,3,6,9],[0,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxD : ZD true Zcs Zbc ZiO := Zy (Zt ZpE (by decide +kernel)) (by decide +kernel)
def ZxE : List Nat := [2,4,8,64,512]
def ZxF : List Nat := [1,16,32,128,256,1024,2048,4096,8192,16384,32768]
def Ztx := Zf ZiO.cuts
def Zty := Zf (ZiO.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zky : ZB true Zcs Zbc ZqZ ZiO 2 2 2047 5 11 2048 17600780175361 36028797018963967 ZxE ZxF Ztx Zty := Zv ZbM ZxD (by decide +kernel)
set_option maxRecDepth 16384 in
def Zra : List (List Nat) := [[0,3,1,2]]
set_option maxRecDepth 16384 in
def Zhd : List (List Nat) := [[w210,w5,w1,w4],[w174,w5,w1,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztz : Zr true Zbc 3 Zhd := Zi (nl := 0) (nx := []) (Zb Zra 0 []) Zky (Zp true Zbc 2) rfl rfl (by decide +kernel)
def ZtA := Zf Zhd
set_option maxRecDepth 16384 in
lemma ZtB : 2 = Zhd.length := rfl
set_option maxRecDepth 16384 in
def Zhe : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtC : Zr true Zbc 4 Zhe := Zi (nl := 2) (nx := ZtA) (Zb Zra 4 [12816]) Zky Ztz ZtB rfl (by decide +kernel)
def ZBc := Zf Zhe
set_option maxRecDepth 16384 in
lemma ZBd : 1 = Zhe.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZiP : ZN true Zcs Zbc 5 := Zs ZbM ZtC (by decide +kernel)

def ZbN : Nat := 163820936154710598
def Zda : List Nat := [0,1,2,3]
def Zrb : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
lemma ZiQ : Zw ZbN Zda Zrb = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZtD : Zc true Zda ZbN (255,4,[1,2,0],false) := Zk (w := 0) ZiQ Zdy ZkR (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlp : List ZA := [(255,4,[1,2,0],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpF : ∀ p ∈ Zlp, Zc true Zda ZbN p := by
  intro p hp
  simp only [Zlp, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZtD
set_option maxRecDepth 16384 in
def ZzC : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiR : ZH := (ZzC.map (ZK true Zlp),[],[[]],[1,2,6,9],[0,3,4,5,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxG : ZD true Zda ZbN ZiR := Zy (Zt ZpF (by decide +kernel)) (by decide +kernel)
def ZxH : List Nat := [2,4,64,512]
def ZxI : List Nat := [1,8,16,32,128,256,1024,2048,4096,8192,16384,32768]
def ZtE := Zf ZiR.cuts
def ZtF := Zf (ZiR.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtG : ZB true Zda ZbN Zrb ZiR 1 1 4095 4 12 4096 68736258049 281474976710655 ZxH ZxI ZtE ZtF := Zv ZiQ ZxG (by decide +kernel)
set_option maxRecDepth 16384 in
def ZzD : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhf : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtH : Zr true ZbN 4 Zhf := Zi (nl := 0) (nx := []) (Zb ZzD 2 [1504]) ZtG (Zp true ZbN 3) rfl rfl (by decide +kernel)
def ZBe := Zf Zhf
set_option maxRecDepth 16384 in
lemma ZBf : 1 = Zhf.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzE : ZN true Zda ZbN 5 := Zs ZiQ ZtH (by decide +kernel)

def Zct : Nat := 16918030148870662856
def Zeh : List Nat := [0,1,2,3]
def Zrc : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
lemma Zei : Zw Zct Zeh Zrc = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zrd : List ZA := []
lemma ZpG : ∀ p ∈ Zrd, Zc true Zeh Zct p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZzF : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZiS : ZH := (ZzF.map (ZK true Zrd),[],[[]],[3,6,7,9,11,13,14,15],[0,1,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxJ : ZD true Zeh Zct ZiS := Zy (Zt ZpG (by decide +kernel)) (by decide +kernel)
def ZxK : List Nat := [8,64,128,512,2048,8192,16384,32768]
def ZxL : List Nat := [1,2,4,16,32,256,1024,4096]
def ZtI := Zf ZiS.cuts
def ZtJ := Zf (ZiS.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtK : ZB true Zeh Zct Zrc ZiS 0 0 255 8 8 256 72340172838076673 18446744073709551615 ZxK ZxL ZtI ZtJ := Zv Zei ZxJ (by decide +kernel)
set_option maxRecDepth 16384 in
def ZzG : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhg : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtL : Zr true Zct 3 Zhg := Zi (nl := 0) (nx := []) (Zb ZzG 0 []) ZtK (Zp true Zct 2) rfl rfl (by decide +kernel)
def ZBg := Zf Zhg
set_option maxRecDepth 16384 in
lemma ZBh : 1 = Zhg.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zlq : ZN true Zeh Zct 4 := Zs Zei ZtL (by decide +kernel)

def Zal : Nat := 11926583017889578
def ZaI : List Nat := [0,1,2,3,4]
def Zre : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,3,7),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
lemma ZaS : Zw Zal ZaI Zre = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZtM : Zc true ZaI Zal (65535,5,[3,1,0,2],false) := Zk (w := 0) ZaS ZcU Zli (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtN : Zc true ZaI Zal (858993459,5,[0,2,4,3],false) := Zk (w := 0) ZaS Zeg ZqY (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtO : Zc true ZaI Zal (3435973836,5,[0,3,2,4],false) := Zk (w := 2) ZaS ZbM ZiP (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtP : Zc true ZaI Zal (4042322160,5,[0,3,1,4],false) := Zk (w := 4) ZaS ZiQ ZzE (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtQ : Zc true ZaI Zal (50529027,3,[0,3,4],false) := Zk (w := 0) ZaS Zad Zaj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtR : Zc true ZaI Zal (202116108,3,[0,3,4],false) := Zk (w := 2) ZaS Zad Zaj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtS : Zc true ZaI Zal (2863311530,4,[2,3,4,1],true) := Zk (w := 1) ZaS Zei Zlq (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlr : List ZA := [(65535,5,[3,1,0,2],false),(858993459,5,[0,2,4,3],false),(3435973836,5,[0,3,2,4],false),(4042322160,5,[0,3,1,4],false),(50529027,3,[0,3,4],false),(202116108,3,[0,3,4],false),(2863311530,4,[2,3,4,1],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpH : ∀ p ∈ Zlr, Zc true ZaI Zal p := by
  intro p hp
  simp only [Zlr, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ZtM
  · exact ZtN
  · exact ZtO
  · exact ZtP
  · exact ZtQ
  · exact ZtR
  · exact ZtS
set_option maxRecDepth 16384 in
def ZzH : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(0,[(0,2,3)]),(0,[]),(1,[]),(2,[]),(3,[]),(1,[(0,0,1)]),(4,[]),(5,[]),(6,[]),(2,[(2,1,3)]),(1,[(3,2,3)]),(3,[(2,1,3)])]
set_option maxRecDepth 16384 in
def ZiT : ZH := (ZzH.map (ZK true Zlr),[],[[]],[1,3,5,8,9,10,11,12,14,17,19,21],[0,2,4,6,7,13,15,16,18,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxM : ZD true ZaI Zal ZiT := Zy (Zt ZpH (by decide +kernel)) (by decide +kernel)
def ZxN : List Nat := [2,8,32,256,512,1024,2048,4096,16384,131072,524288,2097152]
def ZxO : List Nat := [1,4,16,64,128,8192,32768,65536,262144,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def ZtT := Zf ZiT.cuts
def ZtU := Zf (ZiT.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zdb : ZB true ZaI Zal Zre ZiT 13 13 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) ZxN ZxO ZtT ZtU := Zv ZaS ZxM (by decide +kernel)
set_option maxRecDepth 16384 in
def ZiU : List (List Nat) := [[5,3,2,4,13,7,9,10,11,14,12,15,16,0,17,8],[6,1]]
set_option maxRecDepth 16384 in
def Zhh : List (List Nat) := [[w124,w67,w49,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtV : Zr true Zal 3 Zhh := Zi (nl := 0) (nx := []) (Zb ZiU 0 []) Zdb (Zp true Zal 2) rfl rfl (by decide +kernel)
def ZtW := Zf Zhh
set_option maxRecDepth 16384 in
lemma ZtX : 1 = Zhh.length := rfl
set_option maxRecDepth 16384 in
def Zhi : List (List Nat) := [[w124,w67,w5,w1,w4],[w124,w49,w5,w1,w2],[w124,w144,w5,w1,w4],[w67,w49,w1,w2,w0],[w5,w1,w4,w2,w175]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtY : Zr true Zal 4 Zhi := Zi (nl := 1) (nx := ZtW) (Zb ZiU 2 [228]) Zdb ZtV ZtX rfl (by decide +kernel)
def ZtZ := Zf Zhi
set_option maxRecDepth 16384 in
lemma Zua : 5 = Zhi.length := rfl
set_option maxRecDepth 16384 in
def Zhj : List (List Nat) := [[w124,w5,w1,w4,w2],[w67,w5,w1,w4,w2,w0],[w49,w5,w1,w2,w0],[w144,w5,w1,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zub : Zr true Zal 5 Zhj := Zi (nl := 5) (nx := ZtZ) (Zb ZiU 34 [0x7aa40ba9782b2b87,0x662e50041b23b318,0xb1396b5b4b1b]) Zdb ZtY Zua rfl (by decide +kernel)
def Zuc := Zf Zhj
set_option maxRecDepth 16384 in
lemma Zud : 4 = Zhj.length := rfl
set_option maxRecDepth 16384 in
def Zhk : List (List Nat) := [[w5,w1,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zue : Zr true Zal 6 Zhk := Zi (nl := 4) (nx := Zuc) (Zb ZiU 26 [0x6961b1e00b0331e1,0x25e03e11e33e01e2,9246]) Zdb Zub Zud rfl (by decide +kernel)
def ZBi := Zf Zhk
set_option maxRecDepth 16384 in
lemma ZBj : 1 = Zhk.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrf : ZN true ZaI Zal 7 := Zs ZaS Zue (by decide +kernel)

def ZbO : Nat := 264027556895392682
def Zdc : List Nat := [0,1,2,3]
def Zrg : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
lemma Zej : Zw ZbO Zdc Zrg = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zuf : Zc true Zdc ZbO (3855,3,[0,3,1],false) := Zk (w := 0) Zej Zad Zaj (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zls : List ZA := [(3855,3,[0,3,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpI : ∀ p ∈ Zls, Zc true Zdc ZbO p := by
  intro p hp
  simp only [Zls, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zuf
set_option maxRecDepth 16384 in
def ZzI : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiV : ZH := (ZzI.map (ZK true Zls),[],[[]],[1,3,5,7,8,9],[0,2,4,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxP : ZD true Zdc ZbO ZiV := Zy (Zt ZpI (by decide +kernel)) (by decide +kernel)
def ZxQ : List Nat := [2,8,32,128,256,512]
def ZxR : List Nat := [1,4,16,64,1024,2048,4096,8192,16384,32768]
def Zug := Zf ZiV.cuts
def Zuh := Zf (ZiV.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zui : ZB true Zdc ZbO Zrg ZiV 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 ZxQ ZxR Zug Zuh := Zv Zej ZxP (by decide +kernel)
set_option maxRecDepth 16384 in
def ZzJ : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhl : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuj : Zr true ZbO 3 Zhl := Zi (nl := 0) (nx := []) (Zb ZzJ 1 [0]) Zui (Zp true ZbO 2) rfl rfl (by decide +kernel)
def ZBk := Zf Zhl
set_option maxRecDepth 16384 in
lemma ZBl : 1 = Zhl.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrh : ZN true Zdc ZbO 4 := Zs Zej Zuj (by decide +kernel)

def Zbd : Nat := 2871898602615802
def ZbP : List Nat := [0,1,2,3,4]
def Zri : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
lemma Zcu : Zw Zbd ZbP Zri = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zuk : Zc true ZbP Zbd (252645135,4,[0,1,4,3],false) := Zk (w := 0) Zcu Zej Zrh (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zul : Zc true ZbP Zbd (3435973836,4,[0,2,4,3],false) := Zk (w := 2) Zcu Zcq Zec (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zum : Zc true ZbP Zbd (3342387,3,[0,2,4],false) := Zk (w := 0) Zcu Zad Zaj (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlt : List ZA := [(252645135,4,[0,1,4,3],false),(3435973836,4,[0,2,4,3],false),(3342387,3,[0,2,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpJ : ∀ p ∈ Zlt, Zc true ZbP Zbd p := by
  intro p hp
  simp only [Zlt, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Zuk
  · exact Zul
  · exact Zum
set_option maxRecDepth 16384 in
def ZzK : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
def ZiW : ZH := (ZzK.map (ZK true Zlt),[],[[]],[1,3,4,5,6,7,8,9,12,13,17,19],[0,2,10,11,14,15,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxS : ZD true ZbP Zbd ZiW := Zy (Zt ZpJ (by decide +kernel)) (by decide +kernel)
def ZxT : List Nat := [2,8,16,32,64,128,256,512,4096,8192,131072,524288]
def ZxU : List Nat := [1,4,1024,2048,16384,32768,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def Zun := Zf ZiW.cuts
def Zuo := Zf (ZiW.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zup : ZB true ZbP Zbd Zri ZiW 3 3 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) ZxT ZxU Zun Zuo := Zv Zcu ZxS (by decide +kernel)
set_option maxRecDepth 16384 in
def ZzL : List (List Nat) := [[2,0,1]]
set_option maxRecDepth 16384 in
def Zhm : List (List Nat) := [[w5,w1,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuq : Zr true Zbd 5 Zhm := Zi (nl := 0) (nx := []) (Zb ZzL 7 [0xe021e011]) Zup (Zp true Zbd 4) rfl rfl (by decide +kernel)
def ZBm := Zf Zhm
set_option maxRecDepth 16384 in
lemma ZBn : 1 = Zhm.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrj : ZN true ZbP Zbd 6 := Zs Zcu Zuq (by decide +kernel)

def ZbQ : Nat := 16920000482298030794
def Zdd : List Nat := [0,1,2,3,4]
def Zrk : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13),(4,0,16)]
set_option maxHeartbeats 0 in
lemma Zek : Zw ZbQ Zdd Zrk = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zur : Zc true Zdd ZbQ (4294901760,5,[2,3,1,0],true) := Zk (w := 16) Zek ZbM ZiP (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlu : List ZA := [(4294901760,5,[2,3,1,0],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpK : ∀ p ∈ Zlu, Zc true Zdd ZbQ p := by
  intro p hp
  simp only [Zlu, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zur
set_option maxRecDepth 16384 in
def ZzM : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiX : ZH := (ZzM.map (ZK true Zlu),[],[[]],[1,3,6,7,9,11,13,14,15,16,17,18,19,22,23,25,27,29,30,31],[0,2,4,5,8,10,12,20,21,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxV : ZD true Zdd ZbQ ZiX := Zy (Zt ZpK (by decide +kernel)) (by decide +kernel)
def ZxW : List Nat := [2,8,64,128,512,2048,8192,16384,32768,65536,131072,262144,524288,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def ZxX : List Nat := [1,4,16,32,256,1024,4096,1048576,2097152,16777216,67108864,268435456]
def Zus := Zf ZiX.cuts
def Zut := Zf (ZiX.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuu : ZB true Zdd ZbQ Zrk ZiX 1 1 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) ZxW ZxX Zus Zut := Zv Zek ZxV (by decide +kernel)
set_option maxRecDepth 16384 in
def ZzN : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhn : List (List Nat) := [[w5,w1,w4,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuv : Zr true ZbQ 5 Zhn := Zi (nl := 0) (nx := []) (Zb ZzN 2 [1504]) Zuu (Zp true ZbQ 4) rfl rfl (by decide +kernel)
def ZBo := Zf Zhn
set_option maxRecDepth 16384 in
lemma ZBp : 1 = Zhn.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrl : ZN true Zdd ZbQ 6 := Zs Zek Zuv (by decide +kernel)

def Zcv : Nat := 16918593107414149834
def Zel : List Nat := [0,1,2,3]
def Zrm : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
lemma Zlv : Zw Zcv Zel Zrm = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zrn : List ZA := []
lemma ZpL : ∀ p ∈ Zrn, Zc true Zel Zcv p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZzO : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZiY : ZH := (ZzO.map (ZK true Zrn),[],[[]],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxY : ZD true Zel Zcv ZiY := Zy (Zt ZpL (by decide +kernel)) (by decide +kernel)
def ZxZ : List Nat := [2,8,64,128,512,2048,8192,16384,32768]
def Zya : List Nat := [1,4,16,32,256,1024,4096]
def Zuw := Zf ZiY.cuts
def Zux := Zf (ZiY.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuy : ZB true Zel Zcv Zrm ZiY 0 0 127 9 7 128 72624976668147841 9223372036854775807 ZxZ Zya Zuw Zux := Zv Zlv ZxY (by decide +kernel)
set_option maxRecDepth 16384 in
def ZzP : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zho : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuz : Zr true Zcv 3 Zho := Zi (nl := 0) (nx := []) (Zb ZzP 0 []) Zuy (Zp true Zcv 2) rfl rfl (by decide +kernel)
def ZBq := Zf Zho
set_option maxRecDepth 16384 in
lemma ZBr : 1 = Zho.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzQ : ZN true Zel Zcv 4 := Zs Zlv Zuz (by decide +kernel)

def stop_T : Nat := 33579411537608816
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,6,7),(1,5,7),(2,0,4),(3,4,12),(4,0,16),(5,2,34)]
set_option maxHeartbeats 0 in
lemma stop_B : Zw stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma stop_s_0 : Zc true stop_R stop_T (12297829382473034410,8,[5,1,4,2,3],false) := Zk (w := 1) stop_B ZjR Zwi (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_1 : Zc true stop_R stop_T (6148914691236517205,7,[1,2,5,4,3],false) := Zk (w := 0) stop_B ZaD ZqC (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_2 : Zc true stop_R stop_T (1085102592571150095,6,[5,1,0,3,4],false) := Zk (w := 0) stop_B ZdY ZqG (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_3 : Zc true stop_R stop_T (71777214294589695,8,[5,4,2,1,0],false) := Zk (w := 0) stop_B ZdZ ZqI (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_4 : Zc true stop_R stop_T (71777214277877760,5,[4,2,1,0],false) := Zk (w := 32) stop_B ZcU Zli (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_5 : Zc true stop_R stop_T (4294967295,6,[2,1,4,0,3],false) := Zk (w := 0) stop_B ZcV ZqQ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_6 : Zc true stop_R stop_T (281470681808895,7,[1,5,3,2,0],false) := Zk (w := 0) stop_B Zee ZqU (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_7 : Zc true stop_R stop_T (18446744069414584320,7,[1,2,0,4,3],false) := Zk (w := 32) stop_B ZaS Zrf (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_8 : Zc true stop_R stop_T (1085102592318504960,5,[1,0,3,4],false) := Zk (w := 32) stop_B Zeg ZqY (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_9 : Zc true stop_R stop_T (14757395258967641292,6,[5,3,2,4,0],false) := Zk (w := 2) stop_B Zcu Zrj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_10 : Zc true stop_R stop_T (14699973487531969536,4,[5,2,0,4],false) := Zk (w := 10) stop_B Zcq Zec (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_11 : Zc true stop_R stop_T (868082074056920076,4,[5,0,3,4],false) := Zk (w := 2) stop_B Zej Zrh (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_12 : Zc true stop_R stop_T (17361641481138401520,6,[3,0,1,4,5],true) := Zk (w := 4) stop_B Zek Zrl (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_13 : Zc true stop_R stop_T (5787213825698693120,3,[1,4,3],false) := Zk (w := 36) stop_B Zad Zaj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_14 : Zc true stop_R stop_T (289360691352306692,3,[5,4,3],false) := Zk (w := 2) stop_B Zad Zaj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_15 : Zc true stop_R stop_T (1145324612,3,[2,4,3],false) := Zk (w := 2) stop_B Zad Zaj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_16 : Zc true stop_R stop_T (3435973836,4,[2,4,3,0],false) := Zk (w := 2) stop_B Zcq Zec (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_17 : Zc true stop_R stop_T (876173328588,3,[5,2,0],false) := Zk (w := 2) stop_B Zad Zaj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_18 : Zc true stop_R stop_T (224300372118528,3,[5,2,0],false) := Zk (w := 10) stop_B Zad Zaj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_19 : Zc true stop_R stop_T (14757395255531667456,4,[0,4,3,2],true) := Zk (w := 34) stop_B Zei Zlq (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_20 : Zc true stop_R stop_T (361700864106168320,3,[1,4,3],false) := Zk (w := 32) stop_B Zad Zaj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_21 : Zc true stop_R stop_T (17361641477096079360,5,[1,4,0,3],false) := Zk (w := 36) stop_B ZbM ZiP (by decide +kernel)
set_option maxHeartbeats 0 in
lemma stop_s_22 : Zc true stop_R stop_T (4042322160,4,[3,0,1,4],true) := Zk (w := 4) stop_B Zlv ZzQ (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_Z : List ZA := [(12297829382473034410,8,[5,1,4,2,3],false),(6148914691236517205,7,[1,2,5,4,3],false),(1085102592571150095,6,[5,1,0,3,4],false),(71777214294589695,8,[5,4,2,1,0],false),(71777214277877760,5,[4,2,1,0],false),(4294967295,6,[2,1,4,0,3],false),(281470681808895,7,[1,5,3,2,0],false),(18446744069414584320,7,[1,2,0,4,3],false),(1085102592318504960,5,[1,0,3,4],false),(14757395258967641292,6,[5,3,2,4,0],false),(14699973487531969536,4,[5,2,0,4],false),(868082074056920076,4,[5,0,3,4],false),(17361641481138401520,6,[3,0,1,4,5],true),(5787213825698693120,3,[1,4,3],false),(289360691352306692,3,[5,4,3],false),(1145324612,3,[2,4,3],false),(3435973836,4,[2,4,3,0],false),(876173328588,3,[5,2,0],false),(224300372118528,3,[5,2,0],false),(14757395255531667456,4,[0,4,3,2],true),(361700864106168320,3,[1,4,3],false),(17361641477096079360,5,[1,4,0,3],false),(4042322160,4,[3,0,1,4],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_Z_ok : ∀ p ∈ stop_Z, Zc true stop_R stop_T p := by
  intro p hp
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stop_s_0
  · exact stop_s_1
  · exact stop_s_2
  · exact stop_s_3
  · exact stop_s_4
  · exact stop_s_5
  · exact stop_s_6
  · exact stop_s_7
  · exact stop_s_8
  · exact stop_s_9
  · exact stop_s_10
  · exact stop_s_11
  · exact stop_s_12
  · exact stop_s_13
  · exact stop_s_14
  · exact stop_s_15
  · exact stop_s_16
  · exact stop_s_17
  · exact stop_s_18
  · exact stop_s_19
  · exact stop_s_20
  · exact stop_s_21
  · exact stop_s_22
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,1,3)]),(1,[(0,0,1)]),(2,[(0,1,2)]),(0,[(2,1,3)]),(0,[(3,1,3)]),(3,[(0,3,4),(0,2,3)]),(3,[(0,3,4)]),(0,[(3,1,2)]),(3,[(0,3,4),(1,1,3)]),(3,[(0,3,4),(1,1,2)]),(4,[(0,2,3)]),(5,[(0,1,3)]),(6,[(0,0,4)]),(7,[(0,0,2)]),(8,[(0,0,1)]),(0,[(0,0,1),(0,1,3),(2,0,6)]),(3,[(2,3,4),(0,2,3),(2,0,6)]),(1,[(0,0,1),(2,2,5)]),(9,[(2,0,2)]),(9,[]),(7,[(2,0,3),(0,0,2)]),(7,[(0,0,2),(1,1,3)]),(10,[]),(11,[]),(12,[(0,1,2)]),(3,[(3,2,3),(0,3,4)]),(13,[]),(14,[]),(15,[]),(1,[(1,0,3)]),(16,[]),(7,[(0,0,2),(1,0,3)]),(17,[]),(0,[(0,0,1),(2,1,2),(1,4,6)]),(0,[(3,1,4)]),(3,[(0,3,4),(3,1,3)]),(0,[(2,1,2)]),(18,[]),(1,[(2,0,3)]),(19,[]),(1,[(2,0,3),(1,4,5)]),(3,[(0,3,4),(2,0,1),(0,3,6)]),(3,[(1,1,2),(2,3,4)]),(6,[(0,0,4),(2,3,5)]),(0,[(1,2,3)]),(1,[(1,1,3)]),(0,[(3,2,3)]),(1,[(2,1,3)]),(3,[(3,1,2),(0,3,4)]),(20,[]),(0,[(1,0,2)]),(1,[(1,2,3)]),(3,[(1,0,1),(0,3,4)]),(7,[(0,0,2),(2,3,4)]),(3,[(0,3,4),(2,0,1)]),(0,[(2,0,2)]),(1,[(2,2,3)]),(3,[]),(2,[]),(3,[(0,2,3)]),(0,[(0,1,3),(1,2,5)]),(6,[(0,0,3)]),(3,[(0,0,1),(0,2,3),(1,1,6)]),(3,[(1,1,2),(0,3,5)]),(8,[]),(0,[(2,0,2),(0,1,3),(2,5,6)]),(6,[(0,0,3),(2,1,5)]),(5,[]),(7,[]),(0,[(0,1,3),(2,0,5)]),(3,[(0,2,3),(2,0,5)]),(0,[(1,2,3),(0,1,3),(2,0,6)]),(12,[(3,2,4)]),(7,[(2,0,3),(1,4,5)]),(7,[(2,0,3)]),(0,[(0,1,3),(1,2,3)]),(12,[]),(7,[(1,1,3)]),(3,[(0,2,3),(1,1,2)]),(2,[(3,3,4)]),(3,[(2,0,1),(0,2,3),(1,5,6)]),(0,[(2,0,2),(0,1,3),(1,5,6)]),(6,[(0,0,3),(1,1,5)]),(3,[(0,2,3),(2,0,1)]),(0,[(2,0,2),(0,1,3)]),(3,[(2,0,1),(3,2,3)]),(0,[(1,1,3)]),(3,[(1,2,3)]),(0,[(0,0,1),(0,0,3),(1,5,6)]),(21,[]),(3,[(3,2,3)]),(6,[(2,0,3)]),(22,[]),(0,[(2,0,2),(2,1,3)]),(3,[(2,2,3)]),(6,[]),(3,[(1,1,3)]),(3,[(3,1,2),(0,3,5),(2,0,6)]),(3,[(1,1,2),(2,3,5)]),(3,[(3,1,2),(0,3,5)]),(3,[(3,1,3)]),(0,[(2,1,2),(1,4,5)]),(6,[(1,0,2)]),(6,[(2,0,1)]),(3,[(2,0,1),(0,3,5)]),(3,[(0,0,3)]),(3,[(0,0,2)]),(3,[(2,0,2)]),(0,[(0,0,1)]),(6,[(0,0,1)]),(0,[(0,0,1),(1,2,3)]),(0,[(3,2,3),(0,0,1)]),(0,[(0,0,1),(2,0,1),(1,3,6)]),(0,[(0,0,1),(2,0,1),(2,3,6)]),(0,[(2,0,1),(2,3,5),(1,2,6)]),(3,[(2,0,3)]),(0,[(2,0,1)]),(3,[(1,1,2)]),(12,[(3,1,2)]),(0,[(1,2,3),(0,1,5)]),(0,[(1,2,3),(0,1,5),(2,0,6)]),(0,[(3,2,3),(1,2,3)]),(3,[(3,1,2),(1,1,2)]),(0,[(1,2,3),(3,4,5)]),(6,[(3,2,3)]),(3,[(1,1,2),(0,4,5),(2,3,6)]),(6,[(0,3,4),(2,0,5)]),(21,[(2,0,2)]),(3,[(1,1,2),(0,4,5)]),(6,[(0,3,4)]),(0,[(1,2,3),(3,4,5),(0,1,5),(2,0,7)]),(0,[(1,2,3),(3,4,5),(0,1,5)]),(3,[(3,1,2)]),(0,[(0,0,3)]),(6,[(0,1,3)]),(0,[(2,0,3)]),(6,[(2,1,3)]),(3,[(1,0,1)]),(7,[(0,0,3)]),(3,[(2,0,1)]),(0,[(2,0,2),(1,4,5)]),(8,[(3,2,3)]),(7,[(2,3,4)]),(6,[(1,1,2)]),(3,[(2,0,1),(1,2,5)]),(0,[(2,0,2),(1,3,5),(1,4,5)]),(6,[(1,1,3),(1,1,2)]),(0,[(2,0,2),(1,3,5)]),(6,[(1,1,3)]),(0,[(2,0,2),(2,3,5)])]
set_option maxRecDepth 16384 in
def stop_t : ZH := (stop_C.map (ZK true stop_Z),[],[[]],[4,5,6,14,16,17,18,20,21,22,34,35,38,42,43,46,48,49,50,52,53,54],[0,1,2,3,7,8,9,10,11,12,13,15,19,23,24,25,26,27,28,29,30,31,32,33,36,37,39,40,41,44,45,47,51,55,56,57,58,59,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_tp : ZD true stop_R stop_T stop_t := Zy (Zt stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [16,32,64,16384,65536,131072,262144,1048576,2097152,4194304,17179869184,34359738368,274877906944,4398046511104,8796093022208,70368744177664,281474976710656,562949953421312,1125899906842624,4503599627370496,9007199254740992,18014398509481984]
def stop_QM : List Nat := [1,2,4,8,128,256,512,1024,2048,4096,8192,32768,524288,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648,4294967296,8589934592,68719476736,137438953472,549755813888,1099511627776,2199023255552,17592186044416,35184372088832,140737488355328,2251799813685248,36028797018963968,72057594037927936,144115188075855872,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := Zf stop_t.cuts
def stop_K16 := Zf (stop_t.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_cfg : ZB true stop_R stop_T stop_E stop_t 152 152 4398046511103 22 42 4398046511104 (ofL [4398046511105,16777216,281474976710720,1073741824,18014398509486080,68719476736,262144,4398046511105,16777216,281474976710720,1073741824,18014398509486080,68719476736,262144,4398046511105]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,16777215]) stop_PM stop_QM stop_C16 stop_K16 := Zv stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_P : List (List Nat) := [[34,91,66,21,30,29,28,39,97,14,78,69,60,94,46,57],[48,16,70,119,63,141,40,47,2,134,142,38,25,93,125,24],[5,110,15,137,135,0,107,102,41,1,88,6,118,98,52,145],[109,11,37,105,61,144,31,103,10,111,58,92,117,76,108,49],[53,152,13,71,8,139,59,89,26,130,96,153,54,121,154,75],[56,104,12,42,120,156,157,4,155,45,123,7,3,65,62,22],[158,159,161,160,163,162,72,166,165,164,169,68,168,167,87,80],[151,149,35,171,170,50,150,64,172,77,79,112,146,126,131,19],[74,84,124,183,184,113,95,178,174,173,175,177,176,85,86,27],[51,179,180,181,182,129,55,20,147,122,190,192,195,197,191,189],[185,187,188,186,193,194,196,198,101,100,81,17,127,128,116,211],[204,213,214,33,200,201,203,205,212,140,215,208,209,210,206,199],[207,143,202,132,23,43,18,133,73,9,36,148,67,99,82,83],[218,221,219,44,32,106,115,223,216,90,217,220,222,114,138,136]]
set_option maxRecDepth 16384 in
def stop_d_4 : List (List Nat) := [[w104,w113,w1,w2,w0],[w6,w125,w4,w62,w0],[w97,w113,w1,w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_l_4 : Zr true stop_T 4 stop_d_4 := Zi (nl := 0) (nx := []) (Zb stop_P 0 []) stop_cfg (Zp true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := Zf stop_d_4
set_option maxRecDepth 16384 in
lemma stop_n_4 : 3 = stop_d_4.length := rfl
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := [[w38,w6,w4,w2,w18,w3],[w38,w97,w6,w4,w2,w0],[w97,w6,w1,w2,w0,w7],[w113,w10,w1,w2,w0,w3],[w6,w1,w4,w73,w62,w0],[w5,w16,w1,w73,w62,w0],[w38,w6,w4,w2,w0,w176],[w41,w6,w125,w4,w2,w0],[w98,w104,w5,w10,w1,w0],[w98,w21,w10,w1,w0,w3],[w104,w21,w1,w2,w0,w7],[w104,w6,w1,w2,w0,w7],[w97,w5,w1,w4,w53,w0],[w113,w16,w1,w2,w0,w3],[w6,w126,w1,w4,w2,w0],[w5,w125,w1,w4,w62,w0],[w5,w125,w177,w4,w2,w0],[w5,w126,w1,w4,w62,w0],[w5,w1,w211,w73,w62,w0],[w5,w1,w4,w53,w0,w176],[0xfff0f3f00000000,w5,w1,w4,w53,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_l_5 : Zr true stop_T 5 stop_d_5 := Zi (nl := 3) (nx := stop_x_4) (Zb stop_P 12 [0xf88f01f01f60f31f,0xf31f60f60fa5f691,1]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := Zf stop_d_5
set_option maxRecDepth 16384 in
lemma stop_n_5 : 21 = stop_d_5.length := rfl
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := [[w57,w6,w1,w2,w7,w3],[w38,w72,w6,w4,w2,w0,w3],[w38,w127,w6,w4,w2,w0,w3],[w38,w6,w16,w4,w2,w0,w3],[w38,w6,w15,w4,w2,w0,w3],[w38,w6,w25,w4,w2,w0,w3],[w38,w5,w1,w4,w2,w18,w3],[w57,w6,w15,w1,w2,w0,w3],[w41,w72,w6,w1,w4,w2,w0],[w41,w6,w16,w1,w4,w2,w0],[w6,w16,w1,w2,w0,w7,w3],[w6,w15,w1,w2,w0,w7,w3],[w128,w38,w6,w4,w2,w0,w3],[w128,w5,w1,w4,w53,w0,w3],[w178,w38,w6,w4,w2,w0,w3],[w178,w5,w1,w4,w53,w0,w3],[w179,w38,w6,w4,w2,w0,w3],[w179,w5,w1,w4,w53,w0,w3],[w38,w97,w5,w1,w4,w2,w0],[w38,w6,w4,w53,w0,w3],[w57,w5,w1,w33,w2,w0],[w41,w6,w1,w180,w4,w2,w0],[w41,w6,w1,w4,w73,w2,w0],[w41,w6,w1,w4,w62,w0],[w41,w5,w16,w1,w4,w62,w0],[w41,w5,w16,w1,w73,w2,w0],[w41,w5,w1,w4,w2,w105],[w98,w6,w1,w4,w0,w3],[w98,w6,w1,w0,w7,w3],[w98,w5,w16,w1,w0,w3],[w98,w5,w10,w1,w0,w3],[w72,w5,w1,w4,w53,w0,w3],[w127,w5,w1,w4,w53,w0,w3],[w97,w6,w1,w4,w2,w0],[w97,w5,w1,w2,w0,w7],[w6,w10,w1,w4,w2,w0,w3],[w6,w10,w1,w2,w0,w7,w3],[w6,w1,w4,w2,w0,w18,w3],[w6,w1,w4,w53,w0,w3],[w6,w1,w4,w62,w0,w3],[w5,w16,w1,w4,w53,w0,w3],[w5,w145,w1,w180,w4,w2,w0],[w5,w145,w1,w4,w62,w0],[w5,w15,w1,w4,w53,w0,w3],[w5,w1,w177,w4,w73,w2,w0],[w5,w1,w25,w4,w53,w0,w3],[w5,w1,w4,w73,w62,w0],[w36,w5,w1,w4,w2,w0,w18],[w38,w5,w1,w4,w2,w0,w176],[w57,w5,w1,0xccccfcfc00000000,w2,w0],[0xf3f30000f0f0,w5,w1,w2,w0,w3],[w41,w5,w125,w1,w4,w2,w0],[w41,w5,w126,w1,w4,w2,w0],[w41,w5,w1,w211,w4,w62,w0],[0xff003000ff0030,w5,w1,w4,w0,w3],[0xf000f0c0f000f0c,w5,w1,w4,w53,w0,w3],[w104,w5,w10,w1,w4,w2,w0],[w104,w5,w10,w1,w2,w0,w7],[w104,w5,w1,w2,w0,w7],[0x3333f3f30000f0f0,w5,w1,w2,w0,w3],[0x44444c4c44444c4c,w1,w2,w0,w7,w3],[w113,w1,w4,w2,w0,w3],[w113,w1,w2,w0,w7,w3],[w21,w10,w1,w4,w2,w0,w3],[w21,w10,w1,w2,w0,w7,w3],[w28,w1,w4,w2,w0,w18,w3],[w5,w126,w1,w4,w2,w0],[w5,0xccccc0c0fffff0f0,w1,w2,w0,w3],[w5,w1,0xf000f0c0f000f0c0,w4,w53,w0,w3],[w5,w1,w4,0xfcfc0000fcfcfcfc,w2,w0],[w5,w1,w4,0xff00ffcc00000000,w53,w0,w3],[w5,w1,w2,w0,0xffffc0c0fffff0f0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_l_6 : Zr true stop_T 6 stop_d_6 := Zi (nl := 21) (nx := stop_x_5) (Zb stop_P 347 [0x91c1c0e61e5660e5,0xc71f71f01f42f60f,0x70fc2f60fc3fc3fd,0x7bb0c4c31f98fd2f,0xf07d6f81f73f1c0,0x83f41fe6f52f42f6,0xb8fe2f71fa8fdc07,0xe81f2e081f81f01f,0x62fa1f1e0663e00,0xe4b5fb5f044a1f44,0x4b1f4b1f4f2f3e73,0x666e7600e61e05e,0x1e4c7662e71e6760,0xe7f6ff6f77d0fd0f,0x7d0fd0f77c8f72f3,0xf0e6b70e17782f17,0xc5f1e44f07f07f70,0xb03f03fc1f31f01f,0x1f1e54fd8f31f6b6,0xd1f3b6466ac6c1fc,0xfdd60fe8fec792f6,0x73f73f70f71f6dc1,0x5f5e71e45e0f8f4c,0xe2f41f0e770f70fb,0xa1f213f7e72b2e40,0xe2b23f2bb1f0ed5f,0x1f51f09f2b2b93f0,0x3f219f46b6badad5,0xe02b2b52f29f83f0,0x62f23f13f21e0661,0x7e093f433f39ff2f,0xa2f61e5f4681f73f,0x3f03f2b2b82fe5f,0x3f1e1e5f92f2b2b,0x17f17f3b3b663e01,0xa5f27f27f551e91f,0x1f6d2f1e6acaca5f,0x3e63b3be1f0e61ee,0x6e1f0e6d1fe1fe1f,0xf46691f91f66e1f6,0xb72fa2f6d1f91f91,0x1e64f49fc2f4665d,0x1f0e00e2b1e02b2b,0xb2b37f37f7e0d3f4,0xe2b22774e02]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := Zf stop_d_6
set_option maxRecDepth 16384 in
lemma stop_n_6 : 72 = stop_d_6.length := rfl
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := [[w57,w5,w1,w2,w7,w3],[w38,w72,w5,w1,w4,w2,w0,w3],[w38,w127,w5,w1,w4,w2,w0,w3],[w38,w6,w1,w4,w2,w0,w3],[w38,w6,w4,w2,w0,w3],[w38,w5,w16,w1,w4,w2,w0,w3],[w38,w5,w15,w1,w4,w2,w0,w3],[w38,w5,w1,w25,w4,w2,w0,w3],[w57,w72,w5,w1,w2,w0,w3],[w57,w181,w5,w1,w2,w0,w3],[w57,w6,w1,w4,w2,w0,w3],[w57,w6,w1,w2,w0,w3],[w57,w5,w15,w1,w2,w0,w3],[w57,w5,w1,w26,w2,w0,w3],[w41,w72,w5,w1,w4,w2,w0],[w41,w123,w5,w1,w4,w2,w0],[w41,w6,w1,w4,w2,w0],[w41,w6,w1,w4,w2,w0,w3],[w41,w5,w16,w1,w4,w2,w0],[w41,w5,w1,w4,w26,w2,w0],[w72,w6,w1,w4,w2,w0,w3],[w127,w6,w1,w4,w2,w0,w3],[w123,w5,w1,w2,w0,w7,w3],[w181,w5,w1,w2,w0,w7,w3],[w6,w16,w1,w4,w2,w0,w3],[w6,w15,w1,w4,w2,w0,w3],[w6,w1,w25,w4,w2,w0,w3],[w6,w1,w4,w2,w0,w7,w3],[w6,w1,w4,w2,w0,w14],[w6,w1,w2,w0,w7,w3],[w6,w4,w2,w0,w9,w3],[w5,w16,w1,w2,w0,w7,w3],[w5,w15,w1,w2,w0,w7,w3],[w128,w38,w5,w1,w4,w2,w0,w3],[w178,w38,w5,w1,w4,w2,w0,w3],[w179,w38,w5,w1,w4,w2,w0,w3],[w38,w5,w1,w4,w53,w0,w3],[w57,w5,w212,w1,w2,w0,w3],[w57,w5,w1,0xccccfcfcccccfcfc,w2,w0,w3],[0xfcfc0000fcfc,w5,w1,w4,w2,w0,w3],[w41,w5,w145,w1,w4,w2,w0],[w41,w5,w1,w177,w4,w2,w0],[w41,w5,w1,w180,w4,w2,w0],[w41,w5,w1,w4,w73,w2,w0],[w41,w5,w1,w4,w62,w0],[w98,w5,w1,w4,w0,w3],[w98,w5,w1,w0,w7,w3],[0x3333303033333030,w5,w1,w2,w0,w7,w3],[w97,w5,w1,w4,w2,w0],[w20,w1,w2,w0,w7,w3],[w5,0xc0c0c0c0f0f0f0f0,w1,w2,w0,w3],[w5,w145,w1,w4,w2,w0,w3],[w5,w212,w1,w4,w2,w0,w3],[w5,w10,w1,w4,w2,w0,w3],[w5,w10,w1,w2,w0,w7,w3],[w5,w1,w4,w33,w2,w0],[w5,w1,w4,w2,w0,0xffff0c0cffff0c0c,w3],[w5,w1,w4,w2,w0,w105,w3],[w5,w1,w4,w2,w0,0xffff3333ffff0000,w3],[w5,w1,w4,w2,w0,w18,w3],[w5,w1,w4,w2,w0,w37,w3],[w5,w1,w4,w53,w0,w3],[w5,w1,w4,w62,w0,w3],[w5,w1,0xf3f3f3f3f0f0f0f0,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_l_7 : Zr true stop_T 7 stop_d_7 := Zi (nl := 72) (nx := stop_x_6) (Zb stop_P 1522 [0x6ef1f60f62e1be1b,0xc2c04fe11e74f6e1,0xf5533f84f009b9b2,0xf465d94f06b6b601,0xd0fd0f1c991ebb31,0x71f0e41e7df5f1e0,0x1f1ebb0c0c70f71f,0x2fa1f0e35e001f3d,0xf0c2f3ebb4e042f4,0xf0e30e7d83f0e0e2,0xd02febb042f42f13,0xf42f42fb1f3e91e7,0xe069b9b3e97e7d31,0xf952fd1f02f06f0,0xbc16f00e20f93f2,0xf26f0665dcdca1f0,0x2e52e13e7b1f6430,0x2c551e20e2c00770,0xb2e502e247f0e52c,0x22e028e040f555b5,0x1e6b6604c4c8e502,0x9960f96007709ae5,0xf90ea3f6e592e6b,0xbe40f0e5b1e6b96,0xf3e06b6b62f1e93e,0x4f0e512e23e90ea3,0x7706b6ba4f62f0ea,0xe76b6b0e1c0eed00,0x40f550e02e5eded0,0x3e2d3f28e05b1e5,0xe0220eb4f116e2b,0x1b4f82f1e2c0e33f,0xb0e04e42c2c71101,0xf3e0220e0fd440e4,0xf6e40022e090e0c4,0xff4f51f51fe4f4d4,0xdefd0e4b0e7c0e51,0x51f1e94e082f072f,0xf5d0fd0f6e47e91e,0xf70f70f36f770f70,0x49ae471f71f02f02,0xc70f70f7c7c4991e,0x7f42e7c70f70f7c7,0x5f205f20b2459f25,0xf72f0e35f0e225f1,0x9b0e25f0e033f235,0xb449b9b770e201e,0xfd440e00e469f1e4,0xe00e1000e104b1e4,0xf1c91e45f0e32e66,0x1f0e33e65c2e69d0,0x82f0e61cd0f4c4c0,0xe55f66b0077666e4,0x643e6b65531f5e41,0x18e0cbcb00e3b004,0xe022770e011002e,0xb0e19e0cbcb00e3b,0x3e2b002b2b79f2b2,0xdb2e12f1100551e1,0x1e02f0e3c1f1e12f,0x7c0e6b9c1f46fc1f,0x1fc1f3356f6b6b7c,0xf02f02f6b6bd1f3c,0xfd0fae472f1e6ba2,0xe04dc004c4c01cd0,0x4a1f371f71f6b6b0,0x4c4c1c1c62f92f1e,0x772e5b1fce54dc,0xe689f643e6b1e656,0x9066a2f67f1e6bb7,0x1c990e6d006666f9,0xc65f63e6d4e660f9,0xe50f0e3d1e6991c1,0xe7c1e94e0666b00f,0x11f1e7c3e91e11f1,0x7feecb0e3b7c995e,0x6676f1e93e01e67,0xd75f1e6d3e06692f,0xbd1e63e960f991e6,0xe1c3e91edd1e43de,0x999edd99f87f87f2,0xfa2f1ee3f1e33e93,0x1e9b1e43f1eae3,0x5f86f22f3ff3f0e2,0xe285fa0e43fc5fc,0x4f92f1e04f6b6b9b,0xe2b0eed007701e10,0xed22770e2b0ef3f5,0x5079bbb0c511ed,0xf072c2ce2fe6fd2f,0xd6f23f0097f20f52,0x9ff2fdc078d8dc2f,0x73f73f81f13f00a,0xdd0e0d2f023f0e,0x3f081f041f41ff2f,0xe5222c5773e5be08,0xe2c1e20e2c007705,0xb1e540f550e04e51,0xbdb603e2a7f2ae05,0xb0b4e01ea993e0d,0x4e43e00ea4e02200,0x5e48d0e4a6f7496f,0x3e44e8d007704112,0x1e4fd440e01e4b6f,0x96f0b8e01121e04b,0x2b24e53fe4f16e2b,0xb7b007700e2b222b,0x14f5e2bb6f22b2b7,0x4e63fd4f10e0bc6f,0xfb3f0e411b7f105f,0x6e0b1eb3f1e14fb3,0x3f2e0bc6f0b0ba6f,0x15fdefbf4f40ead3,0x4d2b77c7f6e72b2b,0xe8b1ea2e4c1e3c7e,0x1de3c65f60e10e70,0xf24f5e11e71ea85f,0xd5e71e3c24f6e124,0xe16e3c75f61e10e6,0xe124f6e195f11e76,0xcb00e3b001e624f3,0x12e011002e18e0cb,0x40b0b04fe200552e,0xeb2f0e1cee80f56f,0x2e1b1c1c93f403f1,0x2ecb1eb2f0e1b86f,0xf1ee0f2e17ecbd7f,0xf3e16ee0f5e11e34,0xe32e53e134f3e140,0xbe205b9f004c4c02,0x5e22e0be36e1bc9f,0x4c05d0fd0f55e40b,0x40e8d2e41e8d004c,0x8d7e7fe7f48d8d1e,0x20e2c007702be58d,0xe22c2c772c1e52e,0x66f2e21fbbf7f62c,0x9b0e22f0e04ea21f,0xea0b0b08f2e11e,0x19b22f22f0e19b9b,0xf2e21fcbd9f69b0e,0xe9b1e22f1ea21f76,0xb9b28f118f2e1001,0x19b95f171e100ea9,0x4c4c6e63e3119b1,0x1d3f9eade306e9f0,0xea77be51e00b0b6e,0x1c1c0112c2c4e1c0,0x6db0e01e12c0e17,0xdd3e09b9b02e28e,0x1e2c4f42e038f1e,0xf02051069e06db0e,0x1e20f0e0b8e00b20,0xbf9f1e32f46f0b0b,0xb9b52f9b002e32fb,0xb9b2e1b9b9b0e769,0xb0e27070ec3f2e29,0x6dcdc0b0b48f2e29,0xc5eded5edcdbdcdc,0xe7dcdc0dc0b6dcd,0xeed0e0beded0e70f,0xf02fecdf5f81f001,0xf41f16f6e084f006,0x61f58f4c4c0af041,0xe094f41f41f26f3e,0xe61f0041f41f1af1,0x2b68f02fefb36f42,0x68fadad1e0b6e72b,0xb2ead3e4d2b4c4c,0x2e63e30b5ead4e4d,0x19e35e1062af0077,0xb5e12e02e678f5e]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_x_7 := Zf stop_d_7
set_option maxRecDepth 16384 in
lemma stop_n_7 : 64 = stop_d_7.length := rfl
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := [[w38,w5,w1,w4,w2,w0,w3],[w57,w5,w1,w4,w2,w0,w3],[w57,w5,w1,w2,w0,w3],[w41,w5,w1,w4,w2,w0],[w41,w5,w1,w4,w2,w0,w3],[w72,w5,w1,w4,w2,w0,w3],[w127,w5,w1,w4,w2,w0,w3],[w123,w5,w1,w4,w2,w0,w3],[w181,w5,w1,w4,w2,w0,w3],[w6,w1,w4,w2,w0,w3],[w5,w16,w1,w4,w2,w0,w3],[w5,w15,w1,w4,w2,w0,w3],[w5,w1,w25,w4,w2,w0,w3],[w5,w1,w4,w26,w2,w0,w3],[w5,w1,w4,w2,w0,w9,w3],[w5,w1,w4,w2,w0,w7,w3],[w5,w1,w4,w2,w0,w14],[w5,w1,w2,w0,w7,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_l_8 : Zr true stop_T 8 stop_d_8 := Zi (nl := 64) (nx := stop_x_7) (Zb stop_P 777 [0x56f10286f0e95e0c,0xc67fcc76f0ecc201,0x1e20f0b66f0e33ec,0xe0ca1fd1f0c0c0b0,0xecc0e001f0b1f03f,0xf20f52f90e30e81,0x20f62f3e80ecc002,0xe5b3e87ecc31f20f,0xe1b57f0e1b30e1b5,0xba2f55e20ea2eeb3,0x82f1d2f0e1b06fe5,0xeb4e21e81eeb1b1b,0x5e20e860f81e1b2e,0x2f5f21e5b3e85eeb,0x1e23b60f81eeb46f,0x1e81eebde5b92f5b,0xb3e85eeb72f22e2f,0xf0b06f0b96f0b1e4,0xabb6fababa6f0b16,0xfde4b13f4b0e7b0e,0x81eab23fc2f83f93,0xe0b5e4b7e81eab1e,0xe10e0bb7f0e0b30,0xb3eab77fab1e0b22,0x206fe4bf2f4991e7,0x7b0e0b1e81eab211,0xb0e0b3e81eab0b1e,0x2e7b1e89eab0b1e7,0x2e00f3ea0e1b5e5c,0x3f65e190ea08f0ea,0xe00f232ea02fe5cd,0xf00f5e1501f52c1,0x15e00f4e182f1ea0,0xb220e0b5e8cc2f2e,0x220e0b4e5d2e20b0,0x2fe8ce4f61e20b0b,0x431f43af1e5d1e20,0xe5d6e25ea0b0e20e,0x3ecec36e0d0b2e27,0x18f0e32ef0f1e22e,0xe3de0d3e35e290e3,0xf4e2d4f3e29e323,0xec36e1d23f2e25ef,0x78f21e3f7f14e3ec,0xb90e328f0e35e10f,0x200fe3de1d3e30e0,0x172f5f4f100e10f2,0xe7b5e10f0b0e7b0e,0x15f00feec0eac0b2,0xf95f391e90f3d3f3,0xf37c7c05f9a1fd1,0x92fa2f85f65f91e9,0x5e90fe4f7c7cc4f9,0xedb13ff2f975f7c9,0xe1b0ea02fedb15f6,0xe1b47f0e1b2e9d3,0x1b3397f2e27b2e29,0x3e25b1f59b1e9d2e,0x9d6e284f1b1b1e9d,0xc05f6e6c93f2e25e,0xebc221e12e202fe6,0xe390e0bd7f0e0b5,0xe352f4ed1ebc4112,0xf294f121ebc2e0b0,0x7ebc7b7b0e0b11e2,0xafe9cc4f60b2e7b,0x1e30f2e1b1e10e1b,0x5e20e0b4462f54af,0x11b1b110e1b2e30f,0x30b2e25e30f6e29e,0x302fefcec33efc3e,0x3ead2f7eace33ea3,0x2e136f0e3934ec0f,0x15ec0f337b2e158f,0x2e395f3bdbd83f2e,0xc3bdbd1e80e2d2e5,0xd5e31e4db3db2e3e,0x3e81e2d7e31e82d2,0xde2d4dcdc512e325,0x63320e30b43e8388,0x9e3bec104fe3b65f,0xe81e8bd4f2ea84f2,0x4e8b2e132eac7f11,0x1be8bae160f821e8,0x5e13e81b1b2e126f,0xf211202fe3d75f3d,0x1ea0f1e7b1e81ea0,0xb7b885ea0f1e23e8,0xb5e3ba7fae3b85f3,0x4f48f1138f1e81e8,0xe8bc6f6e8bf4f119,0x1e13e860f881]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_x_8 := Zf stop_d_8
set_option maxRecDepth 16384 in
lemma stop_n_8 : 18 = stop_d_8.length := rfl
set_option maxRecDepth 16384 in
def stop_d_9 : List (List Nat) := [[w5,w1,w4,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_l_9 : Zr true stop_T 9 stop_d_9 := Zi (nl := 18) (nx := stop_x_8) (Zb stop_P 38 [0x2fa2f02feac72fac,0xc2f81eb0f62fb1fd,0xf82f7b7b92f860f,0x31f01ff2f23f81eb,0x5eb0f52f7b7be2f8,0xd1fa1f813f7b8]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := Zf stop_d_9
set_option maxRecDepth 16384 in
lemma stop_n_9 : 1 = stop_d_9.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_L : ZN true stop_R stop_T 10 := Zs stop_B stop_l_9 (by decide +kernel)

def ZbR : Nat := 1781200831592798392
def Zde : List Nat := [0,1,2,3]
def Zro : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
lemma ZiZ : Zw ZbR Zde Zro = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZuA : Zc true Zde ZbR (65280,5,[0,1,2],false) := Zk (w := 8) ZiZ ZjI Zpg (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlw : List ZA := [(65280,5,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpM : ∀ p ∈ Zlw, Zc true Zde ZbR p := by
  intro p hp
  simp only [Zlw, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZuA
set_option maxRecDepth 16384 in
def ZzR : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zja : ZH := (ZzR.map (ZK true Zlw),[],[[]],[3,4,5,7,11,12],[0,1,2,6,8,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyb : ZD true Zde ZbR Zja := Zy (Zt ZpM (by decide +kernel)) (by decide +kernel)
def Zyc : List Nat := [8,16,32,128,2048,4096]
def Zyd : List Nat := [1,2,4,64,256,512,1024,8192,16384,32768]
def ZuB := Zf Zja.cuts
def ZuC := Zf (Zja.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuD : ZB true Zde ZbR Zro Zja 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 Zyc Zyd ZuB ZuC := Zv ZiZ Zyb (by decide +kernel)
set_option maxRecDepth 16384 in
def ZzS : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhp : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuE : Zr true ZbR 5 Zhp := Zi (nl := 0) (nx := []) (Zb ZzS 2 [45024]) ZuD (Zp true ZbR 4) rfl rfl (by decide +kernel)
def ZBs := Zf Zhp
set_option maxRecDepth 16384 in
lemma ZBt : 1 = Zhp.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzT : ZN true Zde ZbR 6 := Zs ZiZ ZuE (by decide +kernel)

def ZbS : Nat := 12320910682756000508
def Zdf : List Nat := [0,1,2,3]
def Zrp : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
lemma Zjb : Zw ZbS Zdf Zrp = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZuF : Zc true Zdf ZbS (3855,3,[0,1,3],false) := Zk (w := 0) Zjb Zcn ZdW (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlx : List ZA := [(3855,3,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpN : ∀ p ∈ Zlx, Zc true Zdf ZbS p := by
  intro p hp
  simp only [Zlx, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZuF
set_option maxRecDepth 16384 in
def ZzU : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zjc : ZH := (ZzU.map (ZK true Zlx),[],[[]],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zye : ZD true Zdf ZbS Zjc := Zy (Zt ZpN (by decide +kernel)) (by decide +kernel)
def Zyf : List Nat := [4,8,16,32,64,128,512,2048,8192,32768]
def Zyg : List Nat := [1,2,256,1024,4096,16384]
def ZuG := Zf Zjc.cuts
def ZuH := Zf (Zjc.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuI : ZB true Zdf ZbS Zrp Zjc 1 1 63 10 6 64 18300341342965825 1152921504606846975 Zyf Zyg ZuG ZuH := Zv Zjb Zye (by decide +kernel)
set_option maxRecDepth 16384 in
def ZzV : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhq : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuJ : Zr true ZbS 3 Zhq := Zi (nl := 0) (nx := []) (Zb ZzV 1 [0]) ZuI (Zp true ZbS 2) rfl rfl (by decide +kernel)
def ZBu := Zf Zhq
set_option maxRecDepth 16384 in
lemma ZBv : 1 = Zhq.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzW : ZN true Zdf ZbS 4 := Zs Zjb ZuJ (by decide +kernel)

def ZbT : Nat := 215613122155512574
def Zdg : List Nat := [0,1,2,3]
def Zrq : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
lemma Zjd : Zw ZbT Zdg Zrq = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZuK : Zc true Zdg ZbT (3855,3,[0,1,3],false) := Zk (w := 0) Zjd Zad Zaj (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zly : List ZA := [(3855,3,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpO : ∀ p ∈ Zly, Zc true Zdg ZbT p := by
  intro p hp
  simp only [Zly, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZuK
set_option maxRecDepth 16384 in
def ZzX : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zje : ZH := (ZzX.map (ZK true Zly),[],[[]],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyh : ZD true Zdg ZbT Zje := Zy (Zt ZpO (by decide +kernel)) (by decide +kernel)
def Zyi : List Nat := [2,4,8,16,32,64,128,512]
def Zyj : List Nat := [1,256,1024,2048,4096,8192,16384,32768]
def ZuL := Zf Zje.cuts
def ZuM := Zf (Zje.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuN : ZB true Zdg ZbT Zrq Zje 1 1 255 8 8 256 72340172838076673 18446744073709551615 Zyi Zyj ZuL ZuM := Zv Zjd Zyh (by decide +kernel)
set_option maxRecDepth 16384 in
def ZzY : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhr : List (List Nat) := [[w5,w1,w4,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuO : Zr true ZbT 3 Zhr := Zi (nl := 0) (nx := []) (Zb ZzY 1 [0]) ZuN (Zp true ZbT 2) rfl rfl (by decide +kernel)
def ZBw := Zf Zhr
set_option maxRecDepth 16384 in
lemma ZBx : 1 = Zhr.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzZ : ZN true Zdg ZbT 4 := Zs Zjd ZuO (by decide +kernel)

def Zg : Nat := 33579411537608816
set_option maxHeartbeats 0 in
lemma ZuP : Zg < 2 ^ 64 := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZuQ : ZaR Zg stop_T = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZuR : Zc true stop_R stop_T (6148914691236517205,7,[1,2,5,4,3],false) := Zk (w := 0) stop_B ZaD ZqC (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuS : Zc true stop_R stop_T (17361641481138401520,6,[3,0,1,4,5],true) := Zk (w := 4) stop_B Zek Zrl (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuT : Zc true stop_R stop_T (17361641477096079360,5,[1,4,0,3],false) := Zk (w := 36) stop_B ZbM ZiP (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuU : Zc true stop_R stop_T (12297829382473034410,8,[5,1,4,2,3],false) := Zk (w := 1) stop_B ZjR Zwi (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuV : Zc true stop_R stop_T (71777214294589695,8,[5,4,2,1,0],false) := Zk (w := 0) stop_B ZdZ ZqI (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuW : Zc true stop_R stop_T (47851476196393130,7,[5,4,2,1],false) := Zk (w := 1) stop_B Zcj Zpj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuX : Zc true stop_R stop_T (187647121205930,6,[1,5,3,2],false) := Zk (w := 1) stop_B Zed ZqS (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuY : Zc true stop_R stop_T (289360691352306692,3,[5,4,3],false) := Zk (w := 2) stop_B Zad Zaj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuZ : Zc true stop_R stop_T (18446744069414584320,7,[1,2,0,4,3],false) := Zk (w := 32) stop_B ZaS Zrf (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zva : Zc true stop_R stop_T (5787213825698693120,3,[1,4,3],false) := Zk (w := 36) stop_B Zad Zaj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZpP : Zc true stop_R stop_T (723401728212336640,4,[1,3,4],false) := Zk (w := 33) stop_B Zdy ZkR (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZpQ : Zc true stop_R stop_T (14699973487531969536,4,[5,2,0,4],false) := Zk (w := 10) stop_B Zcq Zec (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZpR : Zc true stop_R stop_T (281470681808895,7,[1,5,3,2,0],false) := Zk (w := 0) stop_B Zee ZqU (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZpS : Zc true stop_R stop_T (1145324612,3,[2,4,3],false) := Zk (w := 2) stop_B Zad Zaj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZpT : Zc true stop_R stop_T (365072220245,3,[1,2,5],false) := Zk (w := 0) stop_B Zcn ZdW (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZpU : Zc true stop_R stop_T (224300372118528,3,[5,2,0],false) := Zk (w := 10) stop_B Zad Zaj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZpV : Zc true stop_R stop_T (1085102592571150095,6,[5,1,0,3,4],false) := Zk (w := 0) stop_B ZdY ZqG (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZpW : Zc true stop_R stop_T (4294967295,6,[2,1,4,0,3],false) := Zk (w := 0) stop_B ZcV ZqQ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZpX : Zc true stop_R stop_T (361700864106168320,3,[1,4,3],false) := Zk (w := 32) stop_B Zad Zaj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZpY : Zc true stop_R stop_T (14757395258967641292,6,[5,3,2,4,0],false) := Zk (w := 2) stop_B Zcu Zrj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZpZ : Zc true stop_R stop_T (4222189076152335,5,[5,4,1,0],false) := Zk (w := 0) stop_B ZdX ZqE (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqa : Zc true stop_R stop_T (71777214277877760,5,[4,2,1,0],false) := Zk (w := 32) stop_B ZcU Zli (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqb : Zc true stop_R stop_T (14757395255531667456,4,[0,4,3,2],true) := Zk (w := 34) stop_B Zei Zlq (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqc : Zc true stop_R stop_T (4222189075169280,4,[1,4,0],false) := Zk (w := 32) stop_B Zef ZqW (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqd : Zc true stop_R stop_T (1095216660735,6,[1,5,2,0],false) := Zk (w := 0) stop_B ZiZ ZzT (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqe : Zc true stop_R stop_T (65535,4,[2,1,3,0],false) := Zk (w := 0) stop_B ZiG ZqM (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqf : Zc true stop_R stop_T (264913582878960,4,[0,3,5,1],true) := Zk (w := 4) stop_B Zjb ZzW (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqg : Zc true stop_R stop_T (61680,3,[0,3,1],true) := Zk (w := 4) stop_B Zcn ZdW (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqh : Zc true stop_R stop_T (57421771435671756,4,[5,2,4,0],false) := Zk (w := 2) stop_B Zjd ZzZ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqi : Zc true stop_R stop_T (876173328588,3,[5,2,0],false) := Zk (w := 2) stop_B Zad Zaj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqj : Zc true stop_R stop_T (1030792151280,3,[0,5,1],true) := Zk (w := 4) stop_B Zcn ZdW (by decide +kernel)
set_option maxRecDepth 16384 in
def Zlz : List ZA := [(6148914691236517205,7,[1,2,5,4,3],false),(17361641481138401520,6,[3,0,1,4,5],true),(17361641477096079360,5,[1,4,0,3],false),(12297829382473034410,8,[5,1,4,2,3],false),(71777214294589695,8,[5,4,2,1,0],false),(47851476196393130,7,[5,4,2,1],false),(187647121205930,6,[1,5,3,2],false),(289360691352306692,3,[5,4,3],false),(18446744069414584320,7,[1,2,0,4,3],false),(5787213825698693120,3,[1,4,3],false),(723401728212336640,4,[1,3,4],false),(14699973487531969536,4,[5,2,0,4],false),(281470681808895,7,[1,5,3,2,0],false),(1145324612,3,[2,4,3],false),(365072220245,3,[1,2,5],false),(224300372118528,3,[5,2,0],false),(1085102592571150095,6,[5,1,0,3,4],false),(4294967295,6,[2,1,4,0,3],false),(361700864106168320,3,[1,4,3],false),(14757395258967641292,6,[5,3,2,4,0],false),(4222189076152335,5,[5,4,1,0],false),(71777214277877760,5,[4,2,1,0],false),(14757395255531667456,4,[0,4,3,2],true),(4222189075169280,4,[1,4,0],false),(1095216660735,6,[1,5,2,0],false),(65535,4,[2,1,3,0],false),(264913582878960,4,[0,3,5,1],true),(61680,3,[0,3,1],true),(57421771435671756,4,[5,2,4,0],false),(876173328588,3,[5,2,0],false),(1030792151280,3,[0,5,1],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqk : ∀ p ∈ Zlz, Zc true stop_R stop_T p := by
  intro p hp
  simp only [Zlz, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ZuR
  · exact ZuS
  · exact ZuT
  · exact ZuU
  · exact ZuV
  · exact ZuW
  · exact ZuX
  · exact ZuY
  · exact ZuZ
  · exact Zva
  · exact ZpP
  · exact ZpQ
  · exact ZpR
  · exact ZpS
  · exact ZpT
  · exact ZpU
  · exact ZpV
  · exact ZpW
  · exact ZpX
  · exact ZpY
  · exact ZpZ
  · exact Zqa
  · exact Zqb
  · exact Zqc
  · exact Zqd
  · exact Zqe
  · exact Zqf
  · exact Zqg
  · exact Zqh
  · exact Zqi
  · exact Zqj
set_option maxRecDepth 16384 in
def ZAa : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,1)]),(2,[]),(3,[]),(4,[(0,3,4),(1,2,5)]),(5,[(1,2,3)]),(6,[(1,0,3)]),(7,[]),(5,[]),(3,[(0,1,3),(1,1,4)]),(3,[(1,1,4),(0,1,3),(1,2,6)]),(4,[(1,1,2),(0,3,4)]),(8,[(0,0,2),(1,4,5)]),(3,[(1,1,4),(0,1,3),(1,0,6)]),(9,[]),(10,[(1,0,1)]),(11,[]),(5,[(3,2,3)]),(12,[(0,0,4),(1,2,5)]),(3,[(1,1,4),(1,1,3),(0,0,6)]),(6,[(1,0,2)]),(0,[(1,0,3)]),(13,[]),(14,[]),(3,[(0,0,1),(1,1,4)]),(15,[]),(0,[(1,1,3)]),(0,[(1,1,2)]),(5,[(2,0,3)]),(0,[(1,2,3)]),(3,[(1,1,2)]),(5,[(1,1,3)]),(6,[]),(3,[(2,0,1),(3,2,5)]),(16,[]),(5,[(1,1,3),(1,1,2)]),(17,[]),(8,[]),(5,[(0,2,3)]),(3,[(0,1,3),(1,2,5)]),(5,[(0,2,3),(1,0,4)]),(10,[]),(3,[(1,1,3),(0,0,5)]),(5,[(0,0,3)]),(8,[(1,0,3)]),(5,[(1,1,2)]),(5,[(0,0,2)]),(5,[(1,0,2)]),(5,[(1,0,2),(0,3,4)]),(5,[(1,0,1)]),(18,[]),(19,[]),(8,[(0,0,2),(1,0,3)]),(8,[(0,0,2)]),(20,[(0,2,3)]),(3,[(1,1,4),(1,2,3),(2,0,1),(3,2,7)]),(3,[(1,1,4),(2,0,1),(3,2,6)]),(21,[(0,2,3)]),(12,[(0,0,4),(2,3,5)]),(3,[(1,2,3),(2,0,1),(3,2,6),(1,4,7)]),(3,[(1,2,3),(2,0,1),(3,2,6)]),(3,[(2,0,1),(3,2,5),(1,4,6)]),(22,[]),(6,[(0,0,3),(1,1,4)]),(6,[(0,0,3)]),(6,[(0,0,3),(2,1,4)]),(23,[(0,0,2)]),(5,[(2,1,3)]),(24,[(0,0,3)]),(12,[(0,3,4),(2,0,5)]),(4,[(0,3,4),(1,1,3),(0,0,6)]),(4,[(0,3,4),(0,0,3),(1,1,6)]),(4,[(0,3,4),(0,0,3),(1,1,2)]),(24,[(0,0,3),(0,0,1)]),(17,[(1,0,2)]),(5,[(1,1,2),(1,2,3)]),(5,[(1,1,2),(1,0,2)]),(6,[(1,1,3)]),(12,[(0,0,1)]),(5,[(1,1,2),(1,0,3)]),(20,[]),(23,[]),(20,[(0,1,3)]),(5,[(0,2,3),(1,1,4)]),(5,[(2,0,1),(0,2,3),(2,4,5)]),(24,[(0,0,2)]),(10,[(3,1,2)]),(25,[]),(24,[(0,0,2),(1,1,4)]),(8,[(0,0,3)]),(26,[]),(27,[]),(3,[(1,2,3),(1,1,3),(0,0,6)]),(3,[(1,1,3),(1,4,5),(0,0,6)]),(3,[(1,1,2),(1,3,5),(0,0,6)]),(4,[(1,2,3),(0,0,5)]),(3,[(1,1,3),(0,0,5),(1,2,6)]),(24,[]),(24,[(0,2,3)]),(3,[(1,1,4),(1,2,3),(0,5,6)]),(5,[(1,1,2),(0,3,4)]),(5,[(1,1,2),(0,3,4),(2,0,5)]),(28,[]),(29,[]),(24,[(0,0,1)]),(24,[(0,1,2)]),(24,[(1,1,2)]),(24,[(1,1,2),(0,0,4)]),(3,[(1,2,3),(1,1,2),(0,0,6)]),(5,[(1,1,3),(0,0,4)]),(30,[]),(3,[(0,0,1),(1,2,5)]),(3,[(1,2,3),(0,0,1),(1,2,6)]),(3,[(0,0,1),(1,2,3)]),(2,[(0,1,3)]),(3,[(1,2,3),(1,1,5),(0,0,6)]),(3,[(1,2,3),(0,0,5)]),(5,[(0,0,3),(1,1,4)]),(5,[(2,0,1)])]
set_option maxRecDepth 16384 in
def Zka : List Zac := ZAa.map (ZK true Zlz)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zkh : ∀ x ∈ Zka, Zcd true stop_R stop_T x := Zt Zqk (by decide +kernel)
set_option maxRecDepth 16384 in
def Zyk : List Nat := [3518,292,2991,256,3006,2728,333,2799,2763,1171,3429,908,2291,1107,1048,1024,2468,3447,911,906,926,2178,2732,3511,15948036,3994372,14641477,9724358,9457680,5058722,13517254,6125454,7692742,10373154,3995152,10385668]
set_option maxRecDepth 16384 in
def Zyl : List Nat := [3162146,3162128,6087428,6357154,9635874,10367184,5048354,6359074,3162118,3428432,5125648,10414890,9720270,10415331,10415786,14575876,15378979,6873860,5038852,13427460,10381574,7922436,10367202,14641038,6989360,12509956,8053508,6991408,3162274,6113540,9719888,14637316,6989328,3164194,9594914,10367174,6112464,12498978,10659874,3203526,6112784,12497350,13568034,11723524,9593286,3203746,13567504,10368208,6246854,5056528,3428420,13576452,12511492,8054288,806992,2379856,5054598,5054596,7424260,14641634,12378884,7255568,6121955,13576675,14633443,14641635,13577898,3990278,1893126,3992098,7948548,12512004,12495394,5048580,13568260,14626474,14509966,10414862,10367182,10367438,8055267,10413966,12511715,15412451,15377038,15643076,15643078,13512900,15262468,15376900,13527300,15643598,13512910,13513166,7889058,6840482,10367186,14878754,6349572,6119878,12496432,12495408,1859728,6115780,10369122,3990162,7422724,6120656,10379718,6116560,14635462,14641412,3990178,12494352,12512034,12512006,3991186,10368210,1861892,12512014,6624466,14878980,5054608,5056016,7398148]
set_option maxRecDepth 16384 in
def Zh : List (List Nat) := [[8,3,15,26,1,24,17,7,0,23,33,42,1048705,13,63,6],[19,5,21,16,12,52,9,35,38,1048706,37,65,4,82,1048707,54],[3136,1285,27,44,2,98,81,1048703,22,39,53,69,86,45,46,1048708],[1048702,32,1048710,1348,1249,1048711,88,2106,1009,50,79,30,1129,31,1255,985],[1048709,1216,1850,1048700,1048712,51,1048713,1048714,2041,1192,1048715,55,3207,1093,1950,1048699],[36,1048701,3717,1767,1852,1324,1048723,1744,1048698,2797,92,41,2870,3201,1048695,1048717],[75,1048716,47,48,2083,1048697,1048696,910,28,1319,1060,40,1511,4056,1048704,641],[1048718,1196,1158,1885,1048694,1048722,877,105,1048720,1048721,64,1048692,1696,3721,1984,1048724],[1048726,1048687,1702,99,1509,1954,3051,617,1048727,1615,946,4036,91,1163,1048689,1048725],[1186,1314,1048693,49,3739,1960,78,1694,1099,1048691,1048729,1048728,3626,2980,1048688,67],[857,1513,975,4083,3209,3175,1048756,4121,3674,1185,1048684,1048682,1048686,1492,1048753,90],[3114,1837,58,1048685,1048690,1048730,1048762,1048719,1048740,4759,1498,2291,1831,3565,3518,1048761],[1048757,1048681,4690,1048661,1048673,106,3965,1168,4023,1048732,607,1048683,1048738,1048787,1645,1048640],[25,1284,3470,1048735,29,1048750,1048746,1048666,1048675,1848,1048745,1048773,1048649,1048760,1048776,3685],[980,1048679,1048759,1048752,1048672,1048669,2868,2836,1048631,4024,2082,3137,4179,1315,5045,1048775],[1681,3583,1048733,1048737,89,1048663,1048755,1048763,3382,1048660,1048665,1048620,10,1048612,1048830,1048794],[4317,1048609,1048754,1376,1048767,1048778,1048645,1048743,1048674,1048676,3287]]
lemma capStep {D D' : List Zj} (hD : Zd Zg D) (hs : List Nat) (h : ZdC Zg Zka D Zyl Zyk D' hs = true) : Zd Zg D' := ZjB ZuP ZuQ Zkh hD D' hs h
set_option maxRecDepth 16384 in
def Ze : List (List Nat) := [[w0,w1,w3,w2,w4,w5,w6,w7,w8,w9,w11,w12,w10,w13,w14,w15],[w17,w16,w18,w19,w20,w22,w23,w21,w24,w25,w27,w26,w28,w29,w30,w31],[w32,w33,w34,w36,w37,w40,w35,w39,w42,w44,w43,w45,w46,w47,w48,w52],[w51,w55,w56,w50,w54,w61,w60,w59,w58,w49,w66,w64,w65,w63,w71,w68],[w70,w69,w76,w75,w74,w83,w80,w82,w79,w81,w78,w77,w89,w90,w87,w86],[w84,w88,w85,w95,w94,w92,w93,w91,w101,w103,w102,w99,w100,w112,w110,w111],[w106,w108,w109,w107,w96,w116,w119,w117,w122,w114,w120,w121,w115,w118,w105,w142],[w143,w138,w131,w137,w140,w132,w141,w133,w134,w135,w136,w139,w130,w129,w173,w166],[w73,w170,w171,w169,w172,w164,w154,w165,w161,w157,w152,w168,w153,w149,w151,w158],[w155,w167,w163,w159,w156,w147,w162,w160,w150,w148,w146,w202,w203,w200,w194,w201],[w195,w185,w187,w197,w189,w190,w191,w198,w196,w192,w186,w188,w199,w193,w182,w184],[w183,w269,w268,w267,w257,w258,w263,w265,w266,w270,w128,w251,w238,w236,w237,w256],[w250,w253,w239,w242,w259,w260,w261,w248,w262,w245,w246,w264,w254,w235,w215,w230],[w240,w216,w241,w217,w243,w244,w247,w220,w222,w225,w231,w234,w232,w233,w218,w249],[w252,w229,w221,w224,w255,w226,w214,w219,w223,w213,w227,w228,0xffff3c3cffff0000,0x3c3c00000000,0xaaaabebeaaaabebe,0x88888c8c88888888],[0xf8f8fcfcf8f8fcfc,0x8888808088aa80a0,0xaaaa8080aaaa80a0,0xf3f00000000,0xaaaaa2a2aaaaa2a2,0xaaaab3b3aaaab3b3,0x373700003f3f,0xaaaabfbfaaaaaaaa,w126,0xff00ff3f00000000,0xff00ff0cff00ff0c,0x777700004444,0x777700007700,0xaaaaa0a2aaaaa0a2,0xaabba0b3aabba0b3,0x3300330033003f],[0x33003300330f3f,0xc0c4c0c4c0c4c0c4,0xcccccccc00440044,0xffffffff00770000,0xf0f7f0f0f0f7f0f0,0xccffccccccffcccc,0x88f888f888f888f8,0x88ff888888ff8888,0x88ff88ff88888888,0x770077007f007f,0xffff8888ffff88ff,0x33000000ff,0x3300ff00ff,0x2a2a00002a2a,0x333f0000333f,0x330033003f003f],[0xf0f3f0f3f0fff0ff,0x77000000770000,0xf8f8f0f0f8f8f0f0,0xaaaa0000bbbb3333,0xffeeffecffeeffec,0xc0c0c0c0c0f0c0f0,0xcccc0000ffff3333,0xcccccccc00ff00ff,0xff88ff88ff80ff80,0xffccffccffccffc0,0xeeeee0e0ccccc0c0,0xffff0303ffff3333,0xffffc8c8ffffc0c0,0xffccffccffccf0c0,0x3300000033,0xaaaabbbbaaaabbbb],[0xffff0033ffff0033,0x303030333333333,0x303333303033333,0x8888888880808080,0xf0f0f0f080808080,0xf8f8f8f800000000,0xf8f8f8f888888888,0xffff888800000000,0xaaaaa8a8aaaaa8a8,0xaaaaaaa0aaaaaaa0,0xc8c8c8c8c0c0c0c0,0xcccc8888cccc0000,0xeaeac0c0eaeac0c0,0xeeeeccccaaaa0000,0xfcfcccccf0f00000,0xffccffccffc0ffc0],[0xfffcfffc00000000,0xffffccc0ffffccc0,0xffffffccff00ff00,0xffffffccffff0000,0xffffffccffffff00,0xaaaaaaaaaaaa0000,0xeeeecccceeeecccc,0xfafafafaf0f0f0f0,0xfcfcfcfccccccccc,0xfffcfffcfffcfffc,0xffffaaaaffff0000,0xffffffccffffffcc,0xffffffffaaaa0000]]
def Zvb : List Zj := Zm Ze 512 5 [0x3b40802030ed,0x4080259091,0xd68b302845,0xc8c0206979,0x8c0204029fd,0x8c1001021fd]
set_option maxHeartbeats 0 in
lemma ZaZ : Zd Zg Zvb := capStep (ZdS Zg) (Zl 120 0 0 (Zb Zh 1 (unW 2 1))) (by decide +kernel)
def ZhB : List Zj := Zm Ze 512 6 [0x4028020403965,0x1180408050c031,0x1182002040c031,0x1300c02040c031,0x182086040c031,0xd820020403831,0x11820020403831,0x2a020020403831,0x19020020403831,0x18201c0902831,0xc100e04831,0x1820020440135,0x1804120503935,0x1820020403935,0x1804120503135]
set_option maxHeartbeats 0 in
lemma Zoh : Zd Zg ZhB := capStep ZaZ (Zl 120 6 0 (Zb Zh 9 (unW 0x555b7b0184df51b4d 2))) (by decide +kernel)
def ZhC : List Zj := Zm Ze 512 6 [0x180412050397d,0x182002040397d,0x180412050317d,0x81004061dbb9,0x8100406120ed,0x18040805038ed,0x180408020e8ed,0xd8040802030ed,0x190040802030ed,0x18040802778ed,0x18040802270ed,0x8100af008891,0x8100a5a08891,0x37810040608891,0x99bc080203091]
set_option maxHeartbeats 0 in
lemma Zoi : Zd Zg ZhC := capStep ZaZ (Zl 120 6 0 (Zb Zh 13 (unW 0xbef1df8b8bef1dfef1dff71dfe94df005dff71df005dff71df33f 4))) (by decide +kernel)
def ZhD : List Zj := Zm Ze 512 6 [0x9c00a0227091,0x811020227091,0x810380227091,0x810440503845,0x1ad008052d045,0x180566052d045,0x180408f12d045,0x1804081c2d045,0x1804080259045,0x19bc08020e845,0x9c1020203045,0xc804e00203045,0x1838120501045,0x182012020a0cd,0x18200209010cd]
set_option maxHeartbeats 0 in
lemma Zoj : Zd Zg ZhD := capStep ZaZ (Zl 120 6 0 (Zb Zh 11 (unW 0x250669dfccef1dfef1df33f1b1b919df 2))) (by decide +kernel)
def ZhE : List Zj := Zm Ze 512 6 [0x18201c09010cd,0xc1009010cd,0x182012020a199,0x1804120501271,0x1821040203851,0x182008025a851,0x182008025b051,0x1821040203051,0x1820120209051,0x1820120206851,0x1820120208051,0x1804120510051,0xd804120501051,0x184c120501051,0x1804129d01051]
set_option maxHeartbeats 0 in
lemma Zok : Zd Zg ZhE := capStep ZaZ (Zl 120 6 0 (Zb Zh 22 (unW 0x22022222df223e59df581df3c30df2524df830df2320105df0 4))) (by decide +kernel)
def ZhF : List Zj := Zm Ze 512 6 [0xc106701051,0xc109e01051,0x3c100901051,0x1820140902851,0xc100a04851,0x1820c00206a0d,0x1804040d0c179,0xc100e01179,0x8144007059a1,0x8144006059a1,0x195402050382d,0x18fc02050382d,0x195402050302d,0x18fc02050302d,0x18201c020902d]
set_option maxHeartbeats 0 in
lemma Zol : Zd Zg ZhF := capStep ZaZ (Zl 120 6 0 (Zb Zh 25 (unW 0x22e1df77f23323c2507b184df0227b22522002df25 3))) (by decide +kernel)
def ZhG : List Zj := Zm Ze 512 6 [0x18380a020682d,0x18201c020682d,0x18201c020802d,0x183802051002d,0xd83802050102d,0x184c1c050102d,0xc1c300102d,0xc1c840102d,0xc800e0102d,0x3c100e0102d,0x1820140e0282d,0xc100a0702d,0x19180a02069a5,0x18208c02069a5,0xc100e012dd]
set_option maxHeartbeats 0 in
lemma Zom : Zd Zg ZhG := capStep ZaZ (Zl 120 6 0 (Zb Zh 26 (unW 0x25223c225350114df25b25b5b105df679df80e2222df232 3))) (by decide +kernel)
def ZhH : List Zj := Zm Ze 512 6 [0xc100e011c5,0x180408025c3c9,0x8100a0206a15,0x4004080206a15,0x4080501215,0x20020401215,0x18040805069fd,0x18200204069fd,0x1ae40204013cd,0x40805012e9,0x98040805012e9]
set_option maxHeartbeats 0 in
lemma Zon : Zd Zg ZhH := capStep ZaZ (Zl 120 6 0 (Zb Zh 18 (unW 0x2e94df0e2eb4df2350df1b4d8e2105df2002df5525 3))) (by decide +kernel)
set_option maxRecDepth 16384 in
def Zvc : List Zj := ((ZhB ++ (ZhC ++ ZhD)) ++ ((ZhE ++ ZhF) ++ (ZhG ++ ZhH)))
set_option maxRecDepth 16384 in
lemma ZE : Zd Zg Zvc := (Za (Za Zoh (Za Zoi Zoj)) (Za (Za Zok Zol) (Za Zom Zon)))
def ZhI : List Zj := Zm Ze 512 7 [0x13008100a0203965,0x8100a020e965,0x13008100a020e965,0x1300810380203165,0x809804080203165,0x805004080203165,0x30700412050127d,0x1150100a0203281,0x8008a8080203281,0x800858080203281,0x102014040d0c0d9,0x800810040d0c0d9,0x8100a020c0d9,0x400408020c0d9,0x102014040d038d9]
set_option maxHeartbeats 0 in
lemma Zoo : Zd Zg ZhI := capStep ZE (Zl 120 101 0 (Zb Zh 50 (unW 0x2e20e01ef1e25cf1b1e20e01ef2e25cf1b221b2cd0001ffc4f21211206bdf2fd01ef2c10001ff220b21bdf4df1e2635df22ed01ef25cf3e0001ff0e2fc2 8))) (by decide +kernel)
def ZhJ : List Zj := Zm Ze 512 7 [0x800810040d038d9,0x40040802038d9,0x1208100a02030d9,0x8009040802030d9,0x8008580802030d9,0x8098040802030d9,0x8050040802030d9,0x3008100a020ea85,0x3008100a0708aed,0x10201404062dbd1,0x3008100a020396d,0x3008100a020f16d,0x3008100a025e16d,0x300af40a020316d,0x1020080c111213d]
set_option maxHeartbeats 0 in
lemma Zop : Zd Zg ZhJ := capStep ZE (Zl 120 101 0 (Zb Zh 23 (unW 0xb8be8fed1df7440df0b8bd52df003f20e01ef2982df1e20e01ef1e25cf22 4))) (by decide +kernel)
def ZhK : List Zj := Zm Ze 512 7 [0x130081004061213d,0x300810041d0893d,0x30980408020e93d,0x30400408020a93d,0x3008100a0d0c031,0x304004080d0c031,0x30400408020c031,0x30400408050c031,0x30402802040c031,0x182002040c031,0xf008100a1203831,0x304004081203831,0x3008100a0d03831,0x304004080d03831,0x304004081003831]
set_option maxHeartbeats 0 in
lemma Zoq : Zd Zg ZhK := capStep ZE (Zl 120 101 0 (Zb Zh 27 (unW 0x1b5fc70ebfccc3e5eb5640df5640df6cf0e0001ff6cf548ff8f0bc0f0c8b7bfed1df 5))) (by decide +kernel)
def ZhL : List Zj := Zm Ze 512 7 [0x304038080203831,0xf008100a2f03831,0x304004082f03831,0xf008100a1a03831,0x304004081a03831,0xf008100a4703831,0xf00810d40503831,0xf008105a0503831,0x309804080503831,0x328004080503831,0x343004080503831,0x31b804080503831,0xd804080503831,0x2a004080503831,0x30710c080503831]
set_option maxHeartbeats 0 in
lemma Zor : Zd Zg ZhL := capStep ZE (Zl 120 101 0 (Zb Zh 27 (unW 0x737fceb00fc5d00550d52df77fc7057bdf062dfd52dfadfc37 4))) (by decide +kernel)
def ZhM : List Zj := Zm Ze 512 7 [0x30410c080503831,0x790c080503831,0x304038080503831,0x304004120503831,0x1901804120503831,0xf01804120503831,0x7804120503831,0x304004086a03831,0x304004082d03831,0x30404c020403831,0x3040ac020403831,0x304110020403831,0x343020020403831,0x31b820020403831,0x8701820020403831]
set_option maxHeartbeats 0 in
lemma Zos : Zd Zg ZhM := capStep ZE (Zl 120 101 0 (Zb Zh 35 (unW 0xd59df5062df55d52dfcc57062df7d52df0e5b537b0b9df0905033f500e4dfb0f2e3df4df7051f1e01ef 6))) (by decide +kernel)
def ZhN : List Zj := Zm Ze 512 7 [0x5101820020403831,0x1901820020403831,0x2601820020403831,0x1820860403831,0x3040281c0403831,0x18201c0403831,0x1820020903831,0x30400408020e831,0x3008100a0d0f831,0x304004080d0f831,0x30403808020f831,0x3008100a0d0a831,0x304004080d0a831,0x260180408020a831,0x30410c08020a831]
set_option maxHeartbeats 0 in
lemma Zot : Zd Zg ZhN := capStep ZE (Zl 120 101 0 (Zb Zh 48 (unW 0x51f1ba2f50535df55055b55b533f5b537b1e57d55773730d51f351b7331e01ef37553c3793069df 5))) (by decide +kernel)
def ZhO : List Zj := Zm Ze 512 7 [0x3040e008020a831,0x30400408027a831,0x304004080239031,0x23008100a0d03031,0x2304004080d03031,0x1901804080d03031,0x2601804080d03031,0x30410c080d03031,0x304004083c03031,0x1b04004080203031,0x2304004080203031,0x5404004080203031,0x3204004080203031,0x1901804120503031,0x30400408027b031]
set_option maxHeartbeats 0 in
lemma Zou : Zd Zg ZhO := capStep ZE (Zl 120 101 0 (Zb Zh 20 (unW 0x50901e1b531d1b1b3931b1b559e1df5 2))) (by decide +kernel)
def ZhP : List Zj := Zm Ze 512 7 [0x1838020902831,0x1804080503af9,0x3008100a0603935,0x1804080503935,0x304004083c03135,0x102014340203135,0x304004080203135,0x1804080503afd,0x3008100a060397d,0x180408050397d,0x30400408020317d,0x1804120503a89,0x3008100a02033dd,0x3008100406088ed,0x3008100412030ed]
set_option maxHeartbeats 0 in
lemma Zov : Zd Zg ZhP := capStep ZE (Zl 120 101 0 (Zb Zh 47 (unW 0x3cd1fb0f0ed1df4e01ef5b5b0033f3e01effc1bfc5d142df4d3e01ef351ddf6eb5cf5dfcfc5cf1bfc5d5cf142df4d3365b2e01ef5b2e01ef01b5bb0f7b3 8))) (by decide +kernel)
def ZhQ : List Zj := Zm Ze 512 7 [0x3008100a02030ed,0x3098040802030ed,0x18040802030ed,0x102014040708891,0x102014041d08891,0x102014040608891,0x138014040608891,0x102204040608891,0x102070040608891,0x113810040608891,0x800810040608891,0x1900810040608891,0x10201404f808891,0x102014044e08891,0x102014040644091]
set_option maxHeartbeats 0 in
lemma Zow : Zd Zg ZhQ := capStep ZE (Zl 120 101 0 (Zb Zh 43 (unW 0xdf4df1b0b8b35f0b8bd32df0b8b54fd32df0b240df0bf8f550df0be5f1b0b32f0bc0fd32df93f2c54f0b8b0e0b240df0b3e15df3d1f01beb1b44f 8))) (by decide +kernel)
def ZhR : List Zj := Zm Ze 512 7 [0x8100a0227091,0x13008100a0227091,0x300810040608b01,0x309804080203301,0x3008100a020c045,0x30400408020c045,0x3008100a1003845,0x3008100a0203845,0x1b008100a0203845,0xf008100a0203845,0x32008100a0203845,0x3070100a0203845,0x3008240a0203845,0x3008105a0203845,0x304004080203845]
set_option maxHeartbeats 0 in
lemma Zox : Zd Zg ZhR := capStep ZE (Zl 120 101 0 (Zb Zh 22 (unW 0x733f7bc0ff3f7f3f0e70b0b8bed1df240df240df550dfeb0b0b8bcc89f 4))) (by decide +kernel)
def Zem : List Zj := Zm Ze 512 7 [0x1901804080203845,0x300810380503845,0x305004080503845,0x304028020403845,0x3008100a022d045,0x30980408052d045,0x180408052d045,0x3008100a021a045,0x3008100a020f045,0x3008100a020e845,0xc1008100a020e845,0x1b008100a020e845,0xf008100a020e845,0x32008100a020e845,0x3230100a020e845]
set_option maxHeartbeats 0 in
lemma ZlA : Zd Zg Zem := capStep ZE (Zl 120 101 0 (Zb Zh 23 (unW 0x535df0b070b0b0c450dfccccb0f93f8b5e01ef70b0c0b4d0e742f44f 4))) (by decide +kernel)
def Zen : List Zj := Zm Ze 512 7 [0x300810c2020e845,0x30081038020e845,0x30089c08020e845,0x30400408020e845,0x190180408020e845,0x3008100a020f845,0x30400408020f845,0x3008100a020a845,0x30400408020a845,0x3008100a0261045,0x10201404f903045,0x1020880a0203045,0x17d0100a0203045,0x3070100a0203045,0x300bec0a0203045]
set_option maxHeartbeats 0 in
lemma ZlB : Zd Zg Zen := capStep ZE (Zl 120 101 0 (Zb Zh 5 (unW 0x550df62f0bf8f45f 1))) (by decide +kernel)
def Zeo : List Zj := Zm Ze 512 7 [0x3009c00a0203045,0x3008240a0203045,0x300811020203045,0x3008105a0203045,0x300810b80203045,0x1b00810380203045,0x3200810380203045,0x1b04004080203045,0x2304004080203045,0x3204004080203045,0x3099bc080203045,0x19bc080203045,0x300810380227045,0x3008100a0203a21,0x30405808020f30d]
set_option maxHeartbeats 0 in
lemma ZlC : Zd Zg Zeo := capStep ZE (Zl 120 101 0 (Zb Zh 19 (unW 0xc4f31b50fad61f3e12df375f0b0bc0f7d1b87f6e01eff9f750df 4))) (by decide +kernel)
def Zep : List Zj := Zm Ze 512 7 [0x30401004070a0cd,0x30401004060a0cd,0x3008240a020a0cd,0x3040040802038cd,0x3040380802038cd,0x18200802038cd,0x3040380802030cd,0x3070041205010cd,0x18041205010cd,0x30401004070a199,0x30401004060a199,0x3008240a020a199,0x3008100a0203bf1,0x3008100a0203a71,0x3008100a0203271]
set_option maxHeartbeats 0 in
lemma ZlD : Zd Zg Zep := capStep ZE (Zl 120 101 0 (Zb Zh 57 (unW 0x221b243f304f484df930df23ad794df250f75d794dfd30df25d50f8b0ebcc3e0cc008cf0201b01f1e08cf1b24c9df00465df1b33f48bdf5c9df28b7a2f8bb30df7cf 9))) (by decide +kernel)
def Zer : List Zj := Zm Ze 512 7 [0x3008100a0203bf5,0x304010041203851,0x304010040d03851,0x304010041003851,0x3008100a2003851,0x3008100a5603851,0x1020880a0203851,0x1b008100a0203851,0x3098100a0203851,0x300a080a0203851,0x3008113a0203851,0x18205c0203851,0x304058080203851,0x304028080203851,0x7820080203851]
set_option maxHeartbeats 0 in
lemma ZlE : Zd Zg Zer := capStep ZE (Zl 120 101 0 (Zb Zh 45 (unW 0xe21b522773c4f322eb522552c0f32f3769dfe30df21b021b232321b43f1b21b2258f23 5))) (by decide +kernel)
def Zes : List Zj := Zm Ze 512 7 [0x304028080503851,0x1820140403851,0x3008100a025a851,0x3008100a025b051,0x30402808020f851,0x304010041203051,0x304010040d03051,0x304010041003051,0x1020880a0203051,0x1b008100a0203051,0x3098100a0203051,0x300a080a0203051,0x3008113a0203051,0x3008240a0209051,0x3008240a0208051]
set_option maxHeartbeats 0 in
lemma ZlF : Zd Zg Zes := capStep ZE (Zl 120 101 0 (Zb Zh 34 (unW 0xeb43f80fcc7d021b769df702243f0e2535df51b3db9df97f4e1df551b550770e4df9cf0 5))) (by decide +kernel)
def Zet : List Zj := Zm Ze 512 7 [0x3008240a1a01051,0x304024080501051,0x304004120501051,0x31b804120501051,0x1901804120501051,0xf01804120501051,0x6201804120501051,0x7804120501051,0x304038120501051,0x1820120501051,0x1820120401051,0x1820020901051,0x18201c0901051,0xc100901051,0x1828020902851]
set_option maxHeartbeats 0 in
lemma ZlG : Zd Zg Zet := capStep ZE (Zl 120 101 0 (Zb Zh 119 (unW 0x5b2e01ef2e01ef1b5b3c7b000e25250f521b2ad3521b23c09f5b55b7b7b2521e5b1f53564f7b5d25b5b555b44f5b35b32f27b5252553501f7557b1e252ad023c0f6f7b88cf25a3f64f5b7d5b25b7e01ef28b7b20b9df2df1df290f35f520255bb1f0ca0001ff0dbdf2501fdf1df220 14))) (by decide +kernel)
def Zeu : List Zj := Zm Ze 512 7 [0x304010040d0c20d,0x3098100a020ea0d,0x304010040d0320d,0x30400408020aa8d,0x30400408020aa91,0x30400408020c05d,0x30403808020385d,0x30400408023585d,0x30422408020f05d,0x260180408020a85d,0x304004e6020a85d,0x304004e8020a85d,0x30400408027f05d,0x30400408023905d,0x30400408200305d]
set_option maxHeartbeats 0 in
lemma ZlH : Zd Zg Zeu := capStep ZE (Zl 120 101 0 (Zb Zh 18 (unW 0x10ddfc4ff8f7bc4f3c4fc4f3c4ff8ff8f1e2535df021c0001ff 4))) (by decide +kernel)
def Zev : List Zj := Zm Ze 512 7 [0x304004083c0305d,0x1b0400408020305d,0x230400408020305d,0x750400408020305d,0x6c0400408020305d,0x30400408027f85d,0x304004083c03401,0x304004080203405,0x3008100a020a949,0x30400408020a949,0x304004080203311,0x3008100a020c121,0x30400408020c121,0x3008100a020a921,0x30400408020a921]
set_option maxHeartbeats 0 in
lemma ZlI : Zd Zg Zev := capStep ZE (Zl 120 101 0 (Zb Zh 4 (unW 0x1ec4f982df982df 1))) (by decide +kernel)
def Zew : List Zj := Zm Ze 512 7 [0x23008100a0203121,0x2304004080203121,0x102014040616315,0x800810040616315,0x3008100a02038b1,0x3040040802038b1,0x3008100a02358b1,0x3040040802358b1,0x3008100a020f0b1,0x30400408020f0b1,0x3008100a020a8b1,0x30400408020a8b1,0x6c008100a02030b1,0x300b180a02030b1,0x6c040040802030b1]
set_option maxHeartbeats 0 in
lemma ZlJ : Zd Zg Zew := capStep ZE (Zl 120 101 0 (Zb Zh 9 (unW 0xc4f1d775df4ec4f660df660df982df982df 3))) (by decide +kernel)
def Zex : List Zj := Zm Ze 512 7 [0x19018040802030b1,0x26018040802030b1,0x3040058c02030b1,0x3008100a020331d,0x30400408020331d,0x18040a0203979,0x1820020203979,0x18040a0203179,0x1820020203179,0x19008140407059a1,0x19008140406059a1,0x30400404120382d,0x30081405020382d,0x300814208a0382d,0x300814040d0382d]
set_option maxHeartbeats 0 in
lemma ZlK : Zd Zg Zex := capStep ZE (Zl 120 101 0 (Zb Zh 56 (unW 0x2b21b8984df4bf8f8250f261b06bdf9142df1b06bdf977f23323eb9df23226632eb9df22623323c0001ff32322663226860df1d 7))) (by decide +kernel)
def Zey : List Zj := Zm Ze 512 7 [0x304004040d0382d,0xf0081404100382d,0x30400404100382d,0x30081405030382d,0x30081404200382d,0x3008100a200382d,0x3008240a200382d,0x18040a200382d,0x18040a560382d,0x30081404290382d,0xf0081404290382d,0x8880a020382d,0x1b008100a020382d,0x1b008240a020382d,0x3098040a020382d]
set_option maxHeartbeats 0 in
lemma ZlL : Zd Zg Zey := capStep ZE (Zl 120 101 0 (Zb Zh 49 (unW 0x2b9b08b0f464df2208e01ef30643f43f2b2b26324b2b62b022ba2f2bc0f24b2b32f85f2b2b464df00843f1b43f2cc0001ff23 7))) (by decide +kernel)
def Zez : List Zj := Zm Ze 512 7 [0x3128040a020382d,0x820040a020382d,0xd8040a020382d,0x458040a020382d,0x460040a020382d,0x468040a020382d,0x640040a020382d,0x18060a020382d,0x180592020382d,0x180460020382d,0x180508020382d,0x190002020382d,0x782002020382d,0x18040b060382d,0x18051c050382d]
set_option maxHeartbeats 0 in
lemma ZlM : Zd Zg Zez := capStep ZE (Zl 120 101 0 (Zb Zh 104 (unW 0x5b05b5b065b5b005b0fd4df7f4df65b21b5b22529b5b21b5b2529b5b1b5b0e2529b5beb5b22522632629b65b2262b25b5b25fcdf52b205b052b22b005052b25b5b252b22b00fc0001ff002f2b265b2515df62b43f0 11))) (by decide +kernel)
def ZeA : List Zj := Zm Ze 512 7 [0x1a3c02050382d,0x30402802050382d,0x190182802050382d,0xf0182802050382d,0x782802050382d,0x182014010382d,0x18040a028382d,0x18040a028402d,0x18040a028482d,0x30400404120302d,0x300814040d0302d,0x304004040d0302d,0xf0081404100302d,0x30400404100302d,0x30081404200302d]
set_option maxHeartbeats 0 in
lemma ZlN : Zd Zg ZeA := capStep ZE (Zl 120 101 0 (Zb Zh 74 (unW 0x2b843f43f2232b28226377f36676bdf304b685b5b668064b68330036b4b685b5d3f5b53555b5b0e50b9df35ffd4dfdf1df09574df05d0001ff565b05b5b06 8))) (by decide +kernel)
def ZeB : List Zj := Zm Ze 512 7 [0x3008240a200302d,0x18040a200302d,0x30081404290302d,0xf0081404290302d,0x8880a020302d,0x1b008240a020302d,0x3098040a020302d,0x3128040a020302d,0xd8040a020302d,0x460040a020302d,0x180592020302d,0x190182802050302d,0x3070040a020902d,0x18380a021082d,0x3070040a020802d]
set_option maxHeartbeats 0 in
lemma ZlO : Zd Zg ZeB := capStep ZE (Zl 120 101 0 (Zb Zh 82 (unW 0x80f43f5b5d9df5b5bad25b541fcc090fccfd4dfdf1df09226326c9df262b22b008b06c9df08b2b22b00e00df06c9df0e00df2b43f02b9b08b00df02208e01ef410df09e01ef0643f43f2b2b022b4d242df8b26c9df2b0af8b2b2 12))) (by decide +kernel)
def ZeC : List Zj := Zm Ze 512 7 [0x18040aa50102d,0x3070040a1a0102d,0x18054c050102d,0x30403808050102d,0x183920050102d,0x30403812050102d,0x18388a050102d,0x1a9c02050102d,0x30403802050102d,0x31b83802050102d,0x190183802050102d,0xf0183802050102d,0x620183802050102d,0x783802050102d,0x183950050102d]
set_option maxHeartbeats 0 in
lemma ZlP : Zd Zg ZeC := capStep ZE (Zl 120 101 0 (Zb Zh 90 (unW 0x98257bce01ef8b7d5b21e5b5506bdf20b9df255bdf1df8b2a2f064df238255beb35b805b5b4b5b6b1b5b20e5b585074df2535b5b2d0001ff5b20e5b58cf80dbdf774df255b8774df5bbe01ef0e04b6bdf1df228b8b074df5ae01ef0881e0210df 13))) (by decide +kernel)
def ZeD : List Zj := Zm Ze 512 7 [0x18201c050102d,0x18201c040102d,0x18201c090102d,0x18201c010102d,0xc100e0102d,0x18281c010282d,0x300814042003429,0x300814040d0c1a5,0x304004040d0c1a5,0x300814040d031a5,0x304004040d031a5,0x1820020203add,0x18040a02039c5,0x18200202039c5,0x18040a02031c5]
set_option maxHeartbeats 0 in
lemma ZlQ : Zd Zg ZeD := capStep ZE (Zl 120 101 0 (Zb Zh 135 (unW 0xe25f8f5e12df2eb9df20e522f8f5221b5252550e25f8f8cf50e20e52521b5229b223228254f09f221b03ddf02b5b5b01b5b90f550e2527c521b293fb1f3523264f355b57b55d21e5bf0f5b35b39b55b52521e535352521e5353228280e2074df5ae01ef93ff0f2acf0e23 14))) (by decide +kernel)
def ZeE : List Zj := Zm Ze 512 7 [0x18200202031c5,0x1804120501329,0x25008100a0203245,0x25008100a02031d9,0x31580408050395d,0xf0500408050395d,0x180412050132d,0x11828020402862,0x11820140102062,0x1300c140102062,0x18207e0102202,0x10201404104901d,0x30500408054901d,0x38580408050101d,0x36600408050101d]
set_option maxHeartbeats 0 in
lemma ZlR : Zd Zg ZeE := capStep ZE (Zl 120 101 0 (Zb Zh 43 (unW 0x243f3203065fcdf0690f1b0e01ef1b0e01ef1b8b0f01ef074dffe01ef4e043f5b774dfee01ef0e0de01ef22f8f5e12df25eb9df25255 7))) (by decide +kernel)
def ZeF : List Zj := Zm Ze 512 7 [0x30717408050101d,0x3070f408050101d,0x1820ba040101d,0x18207a040101d,0x30700408053681d,0x180412053681d,0x182002043681d,0x1f80408050d01e,0x980408220281e,0x195402090281e,0x18fc02090281e,0x1820aa010201e,0x18207e010201e,0xd82014010201e,0x1182014010201e]
set_option maxHeartbeats 0 in
lemma ZlS : Zd Zg ZeF := capStep ZE (Zl 120 101 0 (Zb Zh 52 (unW 0xe01ef1bb2f61f4dbcf2af1af5a0001ff8bf5cf0e21e351ddf0e22b3027f4df0051ddf03099f200e4df31e2343f1f01ef333e20e30e243f03fd4df3 8))) (by decide +kernel)
def ZeG : List Zj := Zm Ze 512 7 [0x2a02014010201e,0x1902014010201e,0x1804120501249,0x3070040805011b9,0x3660040805011b9,0x18041205011b9,0x18200204011b9,0x180408025c019,0x4174080208019,0x40f4080208019,0x12974080501019,0x3070f4080501019,0x128f4080501019,0x18207acd01019,0x1ae4020401019]
set_option maxHeartbeats 0 in
lemma ZlT : Zd Zg ZeG := capStep ZE (Zl 120 101 0 (Zb Zh 86 (unW 0xb3bcbc0e3ad8b635df32c5e3370df0e31984df43f343f3b31635df31131984df13143f343f1130e1632df313351ddf1351ddf65ddf3bd0001ff0e23222b0243f1f01ef0030099f28cf22b462df2b26651ddf302bb2f1bad 11))) (by decide +kernel)
def ZeH : List Zj := Zm Ze 512 7 [0x195402090281a,0x18fc02090281a,0x18201c090104a,0x1918c00501036,0x1838120501036,0x18208c6001036,0x18201c0901036,0x18201c0901042,0x1838020902882,0xd83802090280a,0x184c1c090280a,0xc1c091800a,0xc100e3380a,0xc100e4f00a,0xc1c840480a]
set_option maxHeartbeats 0 in
lemma ZlU : Zd Zg ZeH := capStep ZE (Zl 120 101 0 (Zb Zh 58 (unW 0x2e01ef45f58cf5becf57bf5225dcf5b0f528cf22f8f52e01efccf55d9df36f07fd4f8207fd4f207fd4f207fd4f43f07ff0f268f42f204f219f2209fcb0001ff2bcf2af1af3af 9))) (by decide +kernel)
def ZeI : List Zj := Zm Ze 512 7 [0xc800e0480a,0x3c100e0480a,0x1820140e04816,0xc100a07026]
set_option maxHeartbeats 0 in
lemma ZlV : Zd Zg ZeI := capStep ZE (Zl 120 101 0 (Zb Zh 25 (unW 0xa40001ff307f5dc0001ff0e55ba40001ff07fd4f00e4df074df07f51b5225b2e01ef29f55b 5))) (by decide +kernel)
set_option maxRecDepth 16384 in
def Zvd : List Zj := (((((ZhI ++ ZhJ) ++ (ZhK ++ ZhL)) ++ ((ZhM ++ ZhN) ++ (ZhO ++ ZhP))) ++ (((ZhQ ++ ZhR) ++ (Zem ++ Zen)) ++ ((Zeo ++ Zep) ++ (Zer ++ Zes)))) ++ ((((Zet ++ Zeu) ++ (Zev ++ Zew)) ++ ((Zex ++ Zey) ++ (Zez ++ ZeA))) ++ (((ZeB ++ ZeC) ++ (ZeD ++ ZeE)) ++ ((ZeF ++ ZeG) ++ (ZeH ++ ZeI)))))
set_option maxRecDepth 16384 in
lemma Zq : Zd Zg Zvd := (Za (Za (Za (Za (Za Zoo Zop) (Za Zoq Zor)) (Za (Za Zos Zot) (Za Zou Zov))) (Za (Za (Za Zow Zox) (Za ZlA ZlB)) (Za (Za ZlC ZlD) (Za ZlE ZlF)))) (Za (Za (Za (Za ZlG ZlH) (Za ZlI ZlJ)) (Za (Za ZlK ZlL) (Za ZlM ZlN))) (Za (Za (Za ZlO ZlP) (Za ZlQ ZlR)) (Za (Za ZlS ZlT) (Za ZlU ZlV)))))
def ZhS : List Zj := Zm Ze 512 8 [0x13008100a0203165,0x60e008100a0203a7d,0x60e008100a020327d,0x3008240a0203b39,0x3008240a0203339,0x1020140410038f9,0x60e008100a02038f9,0x3008240a02038f9,0x3040040802038f9,0x3050040805038f9,0x3008100a020f8f9,0x8008100410030f9,0x2b008100a02030f9,0x25008100a02030f9,0x60e008100a02038e5]
set_option maxHeartbeats 0 in
lemma Zoy : Zd Zg ZhS := capStep Zq (Zl 120 469 0 (Zb Zh 220 (unW 0x2dd0c1f35d64fa2f3b3134af15621ef4af6aedf33beb3e31371f171f6cedf6fb3001314af1316aedf31a7f313860df232271f671f6cedf6b30026363fc371f6ab06e4f3e4f041f229b9b3371f1e280f321b3222b32b271f6671f323004f02bb1f22b6b26c1f35d80f90f334af64af64af0b32630ab063b32f2b7dadf4621ef3621ef32b271f6671ffcf8b6cedf2212f2b2b32b099f00e2b7dadf4621ef3621ef32b271f6671ffcf322b32b004f02bd22df22b3621ef22c1f2621ef3621ef2fcc1feb2621ef2c77f46f133f18b1b2c2d1eb8bcceb28bc2f33f0e0bd421ef0b 28))) (by decide +kernel)
def ZhT : List Zj := Zm Ze 512 8 [0x3008240a02038e5,0x3040040802038e5,0x8008100410030e5,0x60e008100a02030e5,0x25008100a02030e5,0x3008240a02030e5,0x102014040d030d9,0x800810040d030d9,0x40040802030d9,0x3008100a0203431,0x3008100a0203435,0x613008100a0203285,0x3008100a0203285,0x3008100a0203aa5,0x3008240a0203aa5]
set_option maxHeartbeats 0 in
lemma Zoz : Zd Zg ZhT := capStep Zq (Zl 120 469 0 (Zb Zh 190 (unW 0x55b565560655b50e6060e384ddf74f66062cbcbc31b3a621ef3371f71f6cedf600e374f6605af0e19bff3f11ebf3f3c2c0e10b20b20b80f2be19621ef10521efebf3f3c2cc2f1e2bdfeb0bebd1f211d421ef1e10521ef9621ef10bf3f3c77f1e1c2fe2bdfeb8beb280df21d421ef112b02dd1621ef008b0012f0030e01318621ef9f5df0aedfdd3dd7621ef7621ef31b1e320c1f220dfeb119f5df131dd3dd145f316621ef6621ef110e2dd1621ef332e217f3221b222b02dd1621ef00300300032df00 25))) (by decide +kernel)
def ZhU : List Zj := Zm Ze 512 8 [0x3008240a02032a5,0x60102014040608aed,0x6010b0100a020316d,0x663008100a020316d,0x3008100a020316d,0x60102014040608c39,0x6130081004060893d,0x30081004060893d,0x30980408020313d,0x30400408020313d,0x3203008100a0603831,0x3008100a1203831,0x3008100a1003831,0x60e008100a0203831,0x608008100a0203831]
set_option maxHeartbeats 0 in
lemma ZoA : Zd Zg ZhU := capStep Zq (Zl 120 469 0 (Zb Zh 132 (unW 0x6d01b380f00371b0578fc1f373b604d3b7693b00e9000e9cc3b36f64dfc00e40001ff765e0701b3df96c0001ff03bc331b8b0e30b0e33c8b3e36521ef3590df30b0b731df1e3c2fc2f30b1b690df00b0c631dfe43dfc621ef6521efc2f0bbc0b1d33b621ef74fc2f1b80f1b030b0bbc957df1d1b3340f3cf80df30b21df303f7b5b7b67b74f6512f6606 18))) (by decide +kernel)
def ZhV : List Zj := Zm Ze 512 8 [0xf008100a0203831,0x3008240a0203831,0x304004080203831,0x3008100a2f03831,0x3008100a1a03831,0x300810d40503831,0x3008105a0503831,0x300b3c080503831,0x300824080503831,0x30089c080503831,0x321804080503831,0x60a07004080503831,0x307004080503831,0x315804080503831,0x60805004080503831]
set_option maxHeartbeats 0 in
lemma ZoB : Zd Zg ZhV := capStep Zq (Zl 120 469 0 (Zb Zh 233 (unW 0x7d6d368f00373b3b766903b053f990900e9fc9578f6584ddf860001ff0a3f588f78fa9f5dc7f6f7a3f37fc97d3b366d35668f0a3f31b77ad0e37721ef7369673553df6721ef5721ef606606569676965b56060527f4721ef0dc70606369676636007063decdf3721ef02721ef80ffc004f760e3f00d3df1721ef0721ef70080ffc004f7603bb1f60700dc3dff621ef5521ef0cce621ef41f90f761e0d421ef00cc3b75f650ffc00b0f765e030d331b3ad373532f50f0e31e7330905b060030e07b00333b35ecdf7d621ef3538a0001ff0e31e7 27))) (by decide +kernel)
def ZhW : List Zj := Zm Ze 512 8 [0xf05004080503831,0x304004080503831,0x1804080503831,0x8701804080503831,0x5101804080503831,0x1901804080503831,0x3501804080503831,0xf01804080503831,0x7804080503831,0x305004120503831,0x1804120503831,0x304028020403831,0x1820020403831,0x180408050f031,0x60e008100a020f831]
set_option maxHeartbeats 0 in
lemma ZoC : Zd Zg ZhW := capStep Zq (Zl 120 469 0 (Zb Zh 321 (unW 0x90f5c1f5a6dfdc0d3b7b69656f7b3b00d0d060dc0dc0dc60e090356f62e07d80faa73530d55a7eb519fabf5cc57ad55eb3d1f390f335731b389f30d353abf42f0e30e71b1b5b6965b64f0a3f650001ff060dc07afdc00dc090360e07b009306e4f00330e07b003557fc36faa735fc55753f5532f5fc3c0f3353c3702bdfc721ef76535fc0fc64fafc0fc575ffc0fc33b6737dadfb721efa721ef360fc371f60fcf66ab6066fc7fc65fce621ef62ffc0fc75f9fcabfc003bfc7fc6901bdffc0fc1b0dadf9721ef3621efdc08edf7099fc7fc696fc0d421ef5d7099dcadf8721efd421efaa76967fc0aa760dc0dc7dc60e090360e07fc9a66d0d5ab90001ffa2f735b1fdc6af0cc41f42f541f0a2f45f333b353a9f1e30e7 35))) (by decide +kernel)
def ZhX : List Zj := Zm Ze 512 8 [0x608008100a020f831,0xf008100a020f831,0x30400408020f831,0x608008100a020a831,0x3008100a020a831,0x6080500408020a831,0x30400408020a831,0x1e0102014041203031,0x60800810041203031,0x60102014040d03031,0x60800810040d03031,0x60a008100a0d03031,0x608008100a0d03031,0x3008100a0d03031,0x60805004080d03031]
set_option maxHeartbeats 0 in
lemma ZoD : Zd Zg ZhX := capStep Zq (Zl 120 469 0 (Zb Zh 107 (unW 0x3a9f740001ff30ceb0c3cbf60c096dfc2fdcc40001ff030c1d37f250001ff364f03348fadd1f332d7740001ff03b7f1b05ecdf0a7df2d050001ff8b1ba84fa61f84ff4fbbf3c3c5840001ff35f54fca0001ff050001ffa9a0f4f00dc1e084f37f4d0d40001ff30d3eb361feb74fa3533773d621ef374fa3533776d29f0a03 16))) (by decide +kernel)
def ZhY : List Zj := Zm Ze 512 8 [0x304004080d03031,0x60800810041003031,0x1e01020145e0203031,0x608008105e0203031,0x1e0102014340203031,0x60800810340203031,0x1e01020148e0203031,0x1e01021a80a0203031,0x613008100a0203031,0x650008100a0203031,0x686008100a0203031,0x1b008100a0203031,0x54008100a0203031,0x608218100a0203031,0xf218100a0203031]
set_option maxHeartbeats 0 in
lemma ZoE : Zd Zg ZhY := capStep Zq (Zl 120 469 0 (Zb Zh 72 (unW 0x33d621ef31b3a3339fe721ef3051fabf32dba0001ff0abf2e02db9fd721ef0eb2e06d0c01b3771b2d70c0eb31b31b1bb40001ff6b0001ff1b02deb8b0aedfc40001ffeb0c31d0cad3c2f8af0c4d240001ff531e0001ff0c 11))) (by decide +kernel)
def ZhZ : List Zj := Zm Ze 512 8 [0x31c0100a0203031,0x3008240a0203031,0x60800810d40203031,0x60809804080203031,0x60815804080203031,0x60822004080203031,0x68604004080203031,0x10e0304004080203031,0x320304004080203031,0x4c0304004080203031,0x30410c080203031,0x305004120503031,0x1804120503031,0x3008100a02032f9,0x3008100a0203135]
set_option maxHeartbeats 0 in
lemma ZoF : Zd Zg ZhZ := capStep Zq (Zl 120 469 0 (Zb Zh 143 (unW 0x2d2dcc3c2d3bf4f1b3b1b3b03b3363c6670df05af7b7b5b6965b7d07b7b0607b07b7b06dc00dc0907b60e07b0e097b06e4f007b0dc007b2e03ac51f3390f3f0f7f6f3a0e30821ef351feb4d4df0f17f37b1f9eb364f6621ef51f0cb1f1b31b9af44f0c42feb373c0001ff07b7b0905b06007b0e0dc2e0f4f56f9a500af721efdc1e0 17))) (by decide +kernel)
def Zia : List Zj := Zm Ze 512 8 [0x3008100a02032fd,0x3008100a020317d,0x1804080503a89,0x3008100a020343d,0x20402808240608891,0x102014040608891,0x260102014040608891,0x60102014040608891,0x60102014040603845,0x60102014041203845,0x613008100a0203845,0x3008100a0203845,0x6010201404060e845,0x6010201404120e845,0x613008100a020e845]
set_option maxHeartbeats 0 in
lemma ZoG : Zd Zg Zia := capStep Zq (Zl 120 469 0 (Zb Zh 138 (unW 0x41f021df890dfe3f06521efe43df0bcb74f0cd1f1b90f375f1be1f50f3ccccf5f4e0001ff03600001ff770c80f61f42f80f30caaf00c6521efe43dfeeadf61f5db6f7f40001ff6621ef0b8b5db6f03f7ded0001ff0b610001ff7d0b0b1b1b50f6521efc2fed0001ff0b2c9610001ffeb0bad0e0bcc41f88f90b8bcbf33684ddfe1f6e1f064521efa76967fc0aa76090571b60e0903760e072d2d1b3bf4f1b3b1b0a621ef371f60f0001ff6e60df0 22))) (by decide +kernel)
def Zib : List Zj := Zm Ze 512 8 [0x3008100a020e845,0x60102070041203045,0x60800810041203045,0x60102014040d03045,0x60800810040d03045,0x60102014041003045,0x601020700a0203045,0x6015e8100a0203045,0x6010b0100a0203045,0x6d0008100a0203045,0x613008100a0203045,0x3613008100a0203045,0x1e13008100a0203045,0x6413008100a0203045,0x60a008100a0203045]
set_option maxHeartbeats 0 in
lemma ZoH : Zd Zg Zib := capStep Zq (Zl 120 469 0 (Zb Zh 57 (unW 0x3a3fb50001ffa7f1b0b0b0c6af30ba7febcb0b0c1b30c35e6df87f1bcb1821ef450dfb1f7d89f49f0aedfba0001ff150001ff8af1b30b0c050001ff3eb02c0001ff88fa2f0e1b7d80fcc74fa7fc7fdd0001ff089f03f 11))) (by decide +kernel)
def ZeJ : List Zj := Zm Ze 512 8 [0x608008100a0203045,0x693008100a0203045,0x3008100a0203045,0x1b008100a0203045,0xf008100a0203045,0x32008100a0203045,0x61300810380203045,0x300810380203045,0x6130089c080203045,0x30089c080203045,0x60809804080203045,0x320309804080203045,0x60805004080203045,0x304004080203045,0x1901804080203045]
set_option maxHeartbeats 0 in
lemma ZlW : Zd Zg ZeJ := capStep Zq (Zl 120 469 0 (Zb Zh 126 (unW 0xb0b30b30bc2fea3df6521ef42f97d650001ff0b0b0c31d0c3c2f06f0bb1fabf33cb0c3a3f36f0b0b89fd40001ff45fccf2e34821efc2f3c9f3bc450df2c3ccfbc2e33821efc2f337d4d3630001ff7d44f3da0001ffc30001ff46f0b3c2c0bf9f0b8bc2f44f87f8b8b0b0b0c0b0c2821ef32821ef38bc2fb1f240001ff8b8b30e0bebbcb9f6521efc2fa3f64f0cb0e0b0c336521efc2fe3ff40001ff0303fbc3e1febbc421df03 21))) (by decide +kernel)
def ZeK : List Zj := Zm Ze 512 8 [0x613008100a0227045,0x3008100a0227045,0x6aa008100a0203221,0x3008100a0203221,0x6010b0100a020f30d,0x6010201404070a0cd,0x6010201404060a0cd,0x60e008100a02038cd,0x3008100a02038cd,0x60e008100a02030cd,0x6010201404070a199,0x6010201404060a199,0x60102014041203851,0x60102014041003851,0x60102014340203851]
set_option maxHeartbeats 0 in
lemma ZlX : Zd Zg ZeK := capStep Zq (Zl 120 469 0 (Zb Zh 101 (unW 0xb3f22b90001ff0660001ffdde8fd1fccf6f8bf098f9821ef2cc8bf75de5f9821ef220df2ccb2fb90001ff01b0c1f0b70ddf0eb41f0baf008821ef4d01f2e061f0c1f7d1b58b275ddcf58bb30df28bf1b40f37821ef0b0c36821efe86dfc2fcbf640001ff05821ef0b0c90b0b0c450dfd7f03f03febb1f03feb0b660001ff450df8b0b70b0c4db1f001df0b 18))) (by decide +kernel)
def ZeL : List Zj := Zm Ze 512 8 [0x601020700a0203851,0x6010b0100a0203851,0x601138100a0203851,0x60a008100a0203851,0x608008100a0203851,0x637008100a0203851,0x6203008100a0203851,0x3203008100a0203851,0x6a03008100a0203851,0x1e03008100a0203851,0xc403008100a0203851,0xf008100a0203851,0x608070100a0203851,0x3040100a0203851,0x304004080203851]
set_option maxHeartbeats 0 in
lemma ZlY : Zd Zg ZeL := capStep Zq (Zl 120 469 0 (Zb Zh 114 (unW 0x5d22e53c5ecf0e54d6dfc821ef258f55e5f27784ddf1e252c9f290ff9f0e20250f0dcfaa82568fc1f37f6af82ddf68f525a821ef54f7dfb821efa821ef1b5520b772c1f1b02bdf2874ddfe90001ff7dadf250f380fb3f2dcfd7f1b2dd3c50001ff52c1fa3f025564f84d7dfca0001ff06af1b78fc1f384ddf2553dfe1f301f7d40f3051df230b 17))) (by decide +kernel)
def ZeM : List Zj := Zm Ze 512 8 [0x304038080203851,0x1820080203851,0x305004080503851,0x60a008100a020f851,0x60102014041203051,0x60102014041003051,0x60102014340203051,0x601020700a0203051,0x637008100a0203051,0x6203008100a0203051,0x3203008100a0203051,0xc403008100a0203051,0x608070100a0203051,0x3040100a0203051,0x304038080203051]
set_option maxHeartbeats 0 in
lemma ZlZ : Zd Zg ZeM := capStep Zq (Zl 120 469 0 (Zb Zh 136 (unW 0x2521e5a5577c5255d9f584ddf1e25219f2a72202cb041fa825c1f2b2f28c1fb3f2860001ff2dd8220df528c1f01b288bb3f220ebdd80fcc7d03c096dfc1f5a6dfdc578f84ddf1b5d9f056dfd821ef78f8bf5dc70070e25290f521b293f98f50e27c23ca9f7c5224d250f98f0e50ea52521e53c5d9f5558f55f31df55 16))) (by decide +kernel)
def ZeN : List Zj := Zm Ze 512 8 [0x1820080203051,0x300824080501051,0x307004120501051,0x1804120501051,0x3008100a0203aad,0x1020140410032ad,0x30400408020328d,0x608008100a0203291,0x304004080203291,0x60e008100a020385d,0x608008100a020385d,0xf008100a020385d,0x3008240a020385d,0x30400408020385d,0x689008100a020f05d]
set_option maxHeartbeats 0 in
lemma Zma : Zd Zg ZeN := capStep Zq (Zl 120 469 0 (Zb Zh 215 (unW 0x6b3cdbf40fc1f339b9b340f0921ef9bcc33f0e39b337b381f040f1921ef0304b06b4bed7b381f340f0921ef1e3536b13f81f40f0036beb040fc1f33860df1e31b1e3760df13f81f033bc33f0f74f1e31f821ef96fdf31aafdf6310fb2322f821ef6698fdf2300e1f2eb1b5b3555b4de5febebad3c5b35335fd3f35b3530a0001ff53c85b557df40001ff5b7b7b3c5578f5578f32f54d5d1fb6f535578f8050001ff7b5e821ef3504ddf574ddf5bb0f5b0f30e53575501f7b0e25251f521b2a7f51f57277c2a7277c22b0f2cbc31df5577a72 27))) (by decide +kernel)
def ZeO : List Zj := Zm Ze 512 8 [0x608008100a020f05d,0xf008100a020f05d,0x3008240a020f05d,0x30400408020f05d,0x608008100a020a85d,0x3008100a020a85d,0x6080085808020a85d,0x30400408020a85d,0x6080081004120305d,0x60102014040d0305d,0x60800810040d0305d,0x6080081004100305d,0x3008100a200305d,0x6080081092020305d,0x6080081034020305d]
set_option maxHeartbeats 0 in
lemma Zmb : Zd Zg ZeO := capStep Zq (Zl 120 469 0 (Zb Zh 117 (unW 0x9fddf4d81f40f03b85f85f061f5e6df3b3b5e6dff4f8b03b85f9f5df5fadf62f9b75f35fadf3b6b7b035e6dfad81f05d84f3d7b84f3df4f7d1bd1f93f42f40f4d84f7b93d81f00f4f3e03d13f81f080f39b9b340f0921ef9bccf71df3dbf9b339b7b37b381f040f1921ef03012f04b06b4bed7b381f340f0921ef33dbf0e357b6b13f81f40f003 17))) (by decide +kernel)
def ZeP : List Zj := Zm Ze 512 8 [0x1e01022b00a020305d,0x601150100a020305d,0x613008100a020305d,0x663008100a020305d,0x650008100a020305d,0x6d1008100a020305d,0x1b008100a020305d,0x75008100a020305d,0x608009cc0a020305d,0xf009cc0a020305d,0x6080081158020305d,0x608008a808020305d,0x6080092808020305d,0x6082200408020305d,0x6d10400408020305d]
set_option maxHeartbeats 0 in
lemma Zmc : Zd Zg ZeP := capStep Zq (Zl 120 469 0 (Zb Zh 88 (unW 0x9ba2f39fddf62f9b40f75f3013f81f03b7b381f338b33921ef3760df7b13f81f003b81f02feb81f3b040f0921ef00dbf2e03b81f02f781df81f3b09f3df2921ef09f5df0dbf2e06b037b6b9b9fddf3b6bbc9b40f033b6bbc9b05e6df033b6b7b40f0381f3 13))) (by decide +kernel)
def ZeQ : List Zj := Zm Ze 512 8 [0x1a4030400408020305d,0x32030400408020305d,0x4c030400408020305d,0x304004e6020305d,0x3008100a020334d,0xf008100a020334d,0x3008100a0203441,0x3008100a0203949,0x60800810041003149,0x601024440a0203149,0x608008100a0203149,0x304004080203149,0x3008100a0203311,0x60102014040d03121,0x60800810040d03121]
set_option maxHeartbeats 0 in
lemma Zmd : Zd Zg ZeQ := capStep Zq (Zl 120 469 0 (Zb Zh 101 (unW 0xe1f4d1d61f3e1f4d1d31b33b85f85f1bf4f74f3b06921efc3f331b0e38c13f70fdf42f6370fdf00fdf6dda621ef3370fdf65fadf5921ef66060e370fdf68b6603b3381f338b338b5af0e381f668b6605af3860df7b7b339b41f7b331821ef39beb4d41f37b13f81f581df934921ef 14))) (by decide +kernel)
def ZeR : List Zj := Zm Ze 512 8 [0x608008100a0203121,0x3008100a0203121,0x304004080203121,0x601150100a02030b1,0x6010b0100a02030b1,0x608008100a02030b1,0x3008100a02030b1,0x608008a80802030b1,0x608008580802030b1,0x3040040802030b1,0x3008100a0203b51,0x3008140407059dd,0x3008140406059dd,0x3008100a02039dd,0x3008240a02039dd]
set_option maxHeartbeats 0 in
lemma Zme : Zd Zg ZeR := capStep Zq (Zl 120 469 0 (Zb Zh 155 (unW 0x371f330e081f030e0371f330baf081f1e08b3008b012f071f6fc5df8921ef681f74f8b2b0301e4b0833003071f6fc5df8921ef681ff821ef62b03004b7cf0033e7ff821ef6e1fe1f66f821ef0e1f50f1d31d1d31d1dc2f7d460dfeb97f3390f560df340f41fad1d40fb2f31d1df0f1d381f1d1d3460dfc2feb75f3c03560df1d13f81feb03340f80f7d1d1d40fad331d0e31b5e381f2e6061d13f81f391df03 20))) (by decide +kernel)
def ZeS : List Zj := Zm Ze 512 8 [0x3008240a02031dd,0x300814040705c49,0x3008140407059a1,0x3008140406059a1,0x6010201404120382d,0x6010481404120382d,0x30081404120382d,0x300814048a0382d,0x30081404210382d,0x6010201404100382d,0x6010481404100382d,0x30081404100382d,0x300814f0020382d,0x30081496020382d,0x6010201434020382d]
set_option maxHeartbeats 0 in
lemma Zmf : Zd Zg ZeS := capStep Zq (Zl 120 469 0 (Zb Zh 246 (unW 0xb3f26b27f5b13f5bb521ef32f2b0e0f50001ff0e05b0ba0001ff0085055a0f5a3f2b0050076f0050e0808025cc0e5fdda921ef09a0febf5b209db0001ff9bb86954b8c6ddf6fbb96dd8c66b27f5b5b66f5b0d1f2b5b5be50001ff25b0cb0001ff5b55bb5bbb8654b0e5eb6e1f2b965b20554b6b6ba0fa0f09fa0f08521ef03c2b0088f0ca0001ff0e9c89c80e1f54bec6e1f1bbb0806e1fe3f66b27f803440001ff366fcf3912f6973df9921ef6636db0001ff26000e4b683d9f366fcf39973df9921ef663635f26004b54f965b5b665b5963dfc521ef0e6d1f2b66d1f26032f064b8d1df568b71f330e081f08b74f0012f0e0 31))) (by decide +kernel)
def ZeT : List Zj := Zm Ze 512 8 [0x6010481434020382d,0x30081434020382d,0x300b540a020382d,0x3008700a020382d,0x608008100a020382d,0x3203008100a020382d,0x1e03008100a020382d,0xf008100a020382d,0x300a400a020382d,0x3009e40a020382d,0x608008240a020382d,0x3203008240a020382d,0x1e03008240a020382d,0xf008240a020382d,0x3008580a020382d]
set_option maxHeartbeats 0 in
lemma Zmg : Zd Zg ZeT := capStep Zq (Zl 120 469 0 (Zb Zh 199 (unW 0x30905b30e0304b81f6b6b2b555b525530e53539f2b52b52b52bb3fa0fbcf8d2f62513f258ca0001ff563555b52090995bb8962b55b80f2b0e5bfbf5b20e4f5bfc6dfbb5b05bcbf5b5bb5bbb8565352b555b525530e527fd921ef2523539f2b6b2b527f2b6b2bb3fbaf640001ff827fd2f626b13f29b8b6f27f5632053f2005b208521ef0306b676f4b22b225b2256b49f76f56b82822fc5df8921ef6210df2b3fc921ef0222e00f1dfb921ef0082072fb3f20 23))) (by decide +kernel)
def ZeU : List Zj := Zm Ze 512 8 [0x30089c0a020382d,0x3009e80a020382d,0x3009140a020382d,0x3540040a020382d,0x3050040a020382d,0x3040040a020382d,0x3140040a020382d,0x33d8040a020382d,0xd6018040a020382d,0x31018040a020382d,0x19018040a020382d,0x35018040a020382d,0x94018040a020382d,0xf018040a020382d,0x78040a020382d]
set_option maxHeartbeats 0 in
lemma Zmh : Zd Zg ZeU := capStep Zq (Zl 120 469 0 (Zb Zh 332 (unW 0x2b2e3f25b2b860001fffbf35b2a0f2b20c0001ff52200f22b355b2357bed539fe921ef5b2b02b22090f2b9afc9f2b82b29cf22b62b3ed2b5b2b2b02b20bb2bbb66fcf3262b71f62b5b2b2b02b201b2b0e62b27f2b8fcf32862b71f6b2b5b2bb3fc921ef0203c2becf0c9fa0f2b82b82bcc0001ffd2f222b632f282f05b2b0e02dda921ef00306b662b5b2b2b026b4d56b82b52973df9921ef671f52b952050bb66550e62b9520570ddf01e627ff921ef804ddf504ddf58666b2b1e213f5bb521ef09af3a0001ff2130001ff2828adec0001ff227c0e20cf26239b0930030966f5b0e0306b6fc6df0662b952056b7be4f5fc6df6b56b88af0e5963dfc521ef6539fe921ef5b5b80f5b205bc50001ff5b05bcc5b96f1df5b98956522b225b260e1fe1fbb63200206b22b225b260e1fe1f66328282800206b 39))) (by decide +kernel)
def ZeV : List Zj := Zm Ze 512 8 [0x30400408020382d,0x30400412020382d,0x182002020382d,0x30500408050382d,0x30500412050382d,0x182802050382d,0x3008580a020f02d,0x6010481404120302d,0x30081404120302d,0x6010481404100302d,0x30081404100302d,0x300814f0020302d,0x6010481434020302d,0x30081434020302d,0x300b540a020302d]
set_option maxHeartbeats 0 in
lemma Zmi : Zd Zg ZeV := capStep Zq (Zl 120 469 0 (Zb Zh 287 (unW 0x22b225b2256b1cf76f210df6b828c2f212f2fc5df8921ef6210df2b3fc921ef0222e08bc2f04b812f0208bb3f2008b8b562f2b0050076f4b08bc2f04b80812f0028bcc032fdda921ef098b42f5b20f4f59f99521ef94b869521ef54b59f6dd59f4b998b8b97f8b08521ef0eb2b001b01cfc2f9c12f9c9c89c80e1f210df4b1cf6e1fd3f4b09c8030907b30e03012f04b81f6b6b091b1b5b61f0e04df40001ff0dc058fdc00dc05606e4f56506ddc569066e4f5be4f5605dce4f065690665b5605627ff921ef0dce4f00622f5f25b2eb2aafebf35b0e27c21b7d0001ff7c52232a20001ff355b9b7b9b9b5252555b53551b5539b529b29b59b539b5ff1df0e527ff921ef9b329b 33))) (by decide +kernel)
def ZeW : List Zj := Zm Ze 512 8 [0x3008700a020302d,0x3009e40a020302d,0x608008240a020302d,0x3203008240a020302d,0x1e03008240a020302d,0xf008240a020302d,0x3009e80a020302d,0x3540040a020302d,0x3050040a020302d,0x3040040a020302d,0x33d8040a020302d,0xd6018040a020302d,0x31018040a020302d,0x19018040a020302d,0x94018040a020302d]
set_option maxHeartbeats 0 in
lemma Zmj : Zd Zg ZeW := capStep Zq (Zl 120 469 0 (Zb Zh 308 (unW 0x2b5b2b2b02b204b2b4b664b82b8fcf8b212f2b62b71f8b2b5b2bb3fc921ef020eb2b04f0db0001ff8b4b82b8f4f8bd2f2212f2b2b6350001ff28b05b2b0e02dda921ef004b8088b012f06b68b2b5b2b2b026b59f56b8f4f8b212f2b973df9921ef671f8b2b97b207b04b664b8687b512f1e62b1e213f5bb521ef01b7b2fa0001ff4b8287b27c2212f22b40001ff26239b097b007b0966f5b0e04b8087b00dc006b6fc6df0662b97b207b6b7be4f7bfc6df6b7b6b87b512f5963dfc521ef67b22b225b264be1fe1f4b64b4b828212f200206b2b57b5b7b28b1e7b8b00f52512f58b7b39f2b52b522b52bb3f8b80f82d2f62513f2582563555b52094b9f4f54b8912f962b5204e1df2005b208521ef04b4b80809521ef06b8b76f4b 36))) (by decide +kernel)
def ZeX : List Zj := Zm Ze 512 8 [0xf018040a020302d,0x78040a020302d,0x30400412020302d,0x182002020302d,0x30500412050302d,0x182802050302d,0x30700408050102d,0x30700412050102d,0x183802050102d,0x3008100a0203b29,0x3008100a0203a45,0x102014041003245,0x3008100a02039d9,0x601020140421031d9,0x1020140410031d9]
set_option maxHeartbeats 0 in
lemma Zmk : Zd Zg ZeX := capStep Zq (Zl 120 469 0 (Zb Zh 327 (unW 0x13a21ef9f5df1b1dd0dd016621ef0e102023a21efdd1621ef4e02c12a21ef1b174f0011a21ef001272f022a21ef3e01a21ef00570ddf13fe521ef004e7dfe821efb1f500a21ef070a21efcc5eb50f80f5bb0fb2fb0f87f51b3cadb0f5b309f33f3bb554f31b5b364f536b55bc0f55b5357b55355bb5bb5e5f5b5562f575f355bb55356b535535527f5f921ef04ddf574ddf5b542f5ad3554b55356b58097b7b5b42f0e07b7b07b012f0dc07b7b00dc05606e4f7b6507b7b07b69066e4f5be4f7b6012f67b6dc60dce4f06227b25b2eb28af7b7b5b0e27c27b7b212f7b7c22321af37b5b9b7b9b9b27b25257b5b0e7b57b7b7c5212f539b2b27b28b2b1b7b7b5b28b2b27b8b2200f212f8b00f22b37b5b28b58b7b8b239fe921ef5b2b02b22050f2bdd1df7b4b82b28b212f2b2b62b38b 38))) (by decide +kernel)
def ZeY : List Zj := Zm Ze 512 8 [0x3008100a020395d,0x30500408050395d,0x3008100a020f95d,0x62b008100a020315d,0x1e0a008100a020315d,0x3008100a0203b2d,0x3008100a0203a55,0x3008100a020f255,0x3008100a0203ab5,0x3008240a0203ab5,0x3008240a02032b5,0x304004080209062,0x30400408023e062,0x3008100a1006862,0x304004081006862]
set_option maxHeartbeats 0 in
lemma Zml : Zd Zg ZeY := capStep Zq (Zl 120 469 0 (Zb Zh 117 (unW 0xdd2dd228b71f5aa21ef7a21ef553df4a21ef0081f76f8b74f0c2f012f1e09a21ef0571f5aa21ef7a21ef553df4a21ef0081f76f54a21ef1e09a21ef0571f58a21ef7a21ef553df6a21ef0081f76f04a21ef0e01a21efa0fece7f3a21ef0e1f0dbf0e00bece7f3a21ef0e1f0e0570ddf5a21ef13fe521ef0e01b504a21ef2e0a0f1b33fa0fe7f3a21ef74f0e0cc212dfe1f0e7f3a21ef1e070be7f3a21ef0b0e1f2e07 21))) (by decide +kernel)
def ZeZ : List Zj := Zm Ze 512 8 [0x3008b80a0206862,0x3008100a0206862,0xd7008100a0206862,0x23008100a0206862,0xf008100a0206862,0x3230100a0206862,0x3009800a0206862,0x300812260206862,0x300810600206862,0x300810380206862,0x3040045c0206862,0x30089c080206862,0x304004080206862,0xd704004080206862,0x2304004080206862]
set_option maxHeartbeats 0 in
lemma Zmm : Zd Zg ZeZ := capStep Zq (Zl 120 469 0 (Zb Zh 24 (unW 0x380dfca21ef0e2f43df2e2840001ff2233f22d32df22c0f2ba21ef1e2f43df22 4))) (by decide +kernel)
def Zfa : List Zj := Zm Ze 512 8 [0xf04004080206862,0x33e804080206862,0x332004080206862,0x1901804080206862,0x2601804080206862,0x304118080206862,0x304004c00206862,0x305004080506862,0x304028020406862,0x304004080208062,0x18045c0501062,0x300904080501062,0x309804080501062,0x11804080501062,0x1804083001062]
set_option maxHeartbeats 0 in
lemma Zmn : Zd Zg Zfa := capStep Zq (Zl 120 469 0 (Zb Zh 41 (unW 0xe250e2480df3e2412df1e2301df220191dfe1f40f2e2576f1e2dd2b90df512df94fa90df53f66f5740001ff2f32df771df2f32df3e2 7))) (by decide +kernel)
def Zfb : List Zj := Zm Ze 512 8 [0x1820022e01062,0x304004820401062,0x3040042c0401062,0x30404c020401062,0x304028020401062,0x11820020401062,0x7820020401062,0x1300c020401062,0x304028020402862,0x1820140102062,0x30400408021e202,0x182002041e202,0x3008100a024901d,0x3008100a023701d,0x63d008100a020301d]
set_option maxHeartbeats 0 in
lemma Zmo : Zd Zg Zfb := capStep Zq (Zl 120 469 0 (Zb Zh 89 (unW 0x22dd0e46dfeeadf220dfb90001ff3202dd1621ef0087f002b05d006f61e0299f2271fcccc71f87f099f022b5af54f625af2e2712df3e21be90df612df3e5d90df594f2e2612df2e250e2580df5e2512df22810001ff94f800001ff2507f40f291dfe1f40f0e276f50e2 14))) (by decide +kernel)
def Zfc : List Zj := Zm Ze 512 8 [0x32a80408050301e,0x31f80408050301e,0x30400408024b01e,0x30400408100901e,0x30081060020901e,0x3040045c020901e,0x32000408020901e,0x30400408020901e,0x1b0400408020901e,0xf0400408020901e,0x31b80408020901e,0x30403808020901e,0x30400412020901e,0x81044050901e,0x31580408050901e]
set_option maxHeartbeats 0 in
lemma Zmp : Zd Zg Zfc := capStep Zq (Zl 120 469 0 (Zb Zh 29 (unW 0xddfc225f0001ff1e0fa1df2c32df2b41df2c32df0e2f43df22dd23e0df1b3dff7fb32df9e0df1b3dff7fa32df 6))) (by decide +kernel)
def Zfd : List Zj := Zm Ze 512 8 [0x31280408050901e,0xf0500408050901e,0x30402802040901e,0x3008240a104501e,0x3008100a206c01e,0x3008100a201081e,0x1b008100a021081e,0x3098100a021081e,0x30400408023e01e,0x3008100a024b81e,0x32000408024b81e,0x3008100a026c81e,0x3008100a100681e,0x30400408100681e,0x3008b80a020681e]
set_option maxHeartbeats 0 in
lemma Zmq : Zd Zg Zfd := capStep Zq (Zl 120 469 0 (Zb Zh 35 (unW 0xf43df0e2dd2dd2b7720766f906df2b266f2b22b66f2b21b1df4af5fadf9f5df4b1a0df922df94f8a0001fffcddfc 6))) (by decide +kernel)
def Zfe : List Zj := Zm Ze 512 8 [0x3008100a020681e,0x23008100a020681e,0xf008100a020681e,0x3070100a020681e,0x3008240a020681e,0x3008105a020681e,0x30081060020681e,0x3040045c020681e,0x30400408020681e,0x230400408020681e,0xf0400408020681e,0x31b80408020681e,0x190180408020681e,0x260180408020681e,0x30403808020681e]
set_option maxHeartbeats 0 in
lemma Zmr : Zd Zg Zfe := capStep Zq (Zl 120 469 0 (Zb Zh 32 (unW 0xc41df2042df0e20d3df22780df0e2f43df1e20d3df2b1df2b233f82e32dfc1f2b7253f222b78 5))) (by decide +kernel)
def Zff : List Zj := Zm Ze 512 8 [0x30400412020681e,0x30500408050681e,0x30402802040681e,0x80081034020801e,0x50008100a020801e,0xf008240a020801e,0x30081060020801e,0x3040045c020801e,0x82200408020801e,0x510400408020801e,0xf0400408020801e,0x30403808020801e,0x30400412020801e,0x30980408050801e,0x30402802040801e]
set_option maxHeartbeats 0 in
lemma Zms : Zd Zg Zff := capStep Zq (Zl 120 469 0 (Zb Zh 42 (unW 0xf10001ffdd501dfddfc5b1dfdd142dfd41dfdd142dfdde521efdd0dadfddcaf2ddbafdd4b1dfdddd2cafddcaf23a0dfa22df94f52a0dffc66f703b1df2042df2 8))) (by decide +kernel)
def Zfg : List Zj := Zm Ze 512 8 [0x3008240a021001e,0x30400408021001e,0x8100a1a1001e,0x30082408051001e,0x30700408051001e,0x31400408051001e,0x180412051001e,0x182002041001e,0x30700408052b01e,0x180412052b01e,0x182002042b01e,0x10201434021481e,0x1020148e021481e,0x3008240a021481e,0xf008240a021481e]
set_option maxHeartbeats 0 in
lemma Zmt : Zd Zg Zfg := capStep Zq (Zl 120 469 0 (Zb Zh 78 (unW 0x1bdd1bdd2bddcaf2ddcaf0e230e27ce0001ff62b26324b2bf41df27056df32e2ee0001ff1e271b310001ff2b2b022becf2b242df24b2b2b556df5afe41df2b27056df242df510001ff2b2b27f2c1ddf22ce0001ffcaf20caf0227b1df008 12))) (by decide +kernel)
def Zfh : List Zj := Zm Ze 512 8 [0x30400408021481e,0xf0400408021481e,0x30400408021e01e,0x182002041e01e,0x30400408490101e,0x304004082f0101e,0x25008100a1a0101e,0xe0081044050101e,0x82444050101e,0x811b4050101e,0x1b0082408050101e,0x3008a808050101e,0x32e80408050101d,0x31e80408050101d,0x1b0700408050101e]
set_option maxHeartbeats 0 in
lemma Zmu : Zd Zg Zfh := capStep Zq (Zl 120 469 0 (Zb Zh 92 (unW 0x151df20c1fd7f34c2b3364c04d32dd1621ef33ab305dcc34c2b33634c04d323ab30e4f3fc6df5dc12df3c9f2b6b740f81b27f22322ee0001ff6220030051df20c1f3caf2dde7f213f7e7f3e2822df1e271e2dddd7 11))) (by decide +kernel)
def Zfi : List Zj := Zm Ze 512 8 [0x35500408050101e,0x36d80408050101e,0x30980408050101e,0x1b0980408050101e,0xf0980408050101e,0x320980408050101e,0x33180408050101e,0x6e00408050101e,0x1b1400408050101e,0x30983808050101e,0x1804ce050101e,0x30980412050101e,0x31280412050101e,0xd80412050101e,0x4580412050101e]
set_option maxHeartbeats 0 in
lemma Zmv : Zd Zg Zfi := capStep Zq (Zl 120 469 0 (Zb Zh 84 (unW 0x1b52b25b5b22b4d0c1df2b22b00342df02c1df2bdd0b01df1c1df2b9b08b7fa02df52e2576fc1f526b0e2830001ff251df82c1f442df556df5af2322f5f2b6b957df78870df1b2fc21b2b7721b2b200d40001ff2b7780e7931df077 12))) (by decide +kernel)
def Zfj : List Zj := Zm Ze 512 8 [0x4600412050101e,0x4680412050101e,0x6400412050101e,0x309804082d0101e,0x183808300101e,0x180412300101e,0x400408220101e,0x18201c2e0101e,0x30400454040101e,0x30400494040101e,0x3040382c040101e,0x30404c02040101e,0x190184c02040101e,0x3040ac02040101e,0x30409402040101e]
set_option maxHeartbeats 0 in
lemma Zmw : Zd Zg Zfj := capStep Zq (Zl 120 469 0 (Zb Zh 76 (unW 0x7dd7dd71b2daf272fbfd9f40f30af29b40f2551df52252cf0001ff51e230e2600001ff529b5b33f5b2278f5542df522c01df0d3df1b52b24af5b5b21b52b205b02b6c1df52b522b0050 10))) (by decide +kernel)
def Zfk : List Zj := Zm Ze 512 8 [0x5702002040101e,0xd82002040101e,0x1182002040101e,0x3040281c040101e,0x19001c040101e,0x78201c040101e,0x182002670101e,0x1820029e0101e,0x180508090101e,0x190002090101e,0x782002090101e,0x180408053681d,0x31580408051781e,0xf0500408051781e,0x30402802041781e]
set_option maxHeartbeats 0 in
lemma Zmx : Zd Zg Zfk := capStep Zq (Zl 120 469 0 (Zb Zh 127 (unW 0x7a0dfe7fb22df94f6a0df1bfc64fddfc4c2b92b9699f34c2b0eb202766df00ab9ab03071f60ab02b0cc029f60e0400001ff525b2df0001ff5b2400001ff529b5b2df0001ff5b2400001ff529b25b9cf5b22240001ff52252cb0001ff52bcf50e276f522642df529b2851df50e25221b52da21ef9942df525a0df751df94f3880df2e21b6e2922df3e230e2 18))) (by decide +kernel)
def Zfl : List Zj := Zm Ze 512 8 [0xf0500408050d01e,0x30402802040d01e,0xf0500408052381e,0xf05004082d0281e,0x1804128e0281e,0x309804081c0281e,0x30504c02040281e,0x195402040281e,0x1b7402040281e,0x18fc02040281e,0x1b7802040281e,0x32802802040281e,0x31b82802040281e,0xd82802040281e,0x2a02802040281e]
set_option maxHeartbeats 0 in
lemma Zmy : Zd Zg Zfl := capStep Zq (Zl 120 469 0 (Zb Zh 81 (unW 0xfc2b0df0fcfce4fb22df0fc1b0df0fcfce4f922df0eb5c40001ff7b3f75d6337453df64e0df3b0efc41febfc7fc622df5d636371f76ae0df3b1efc0ebfc7522dfd10001ff1bfc70f01df4d0001ff0d1df6ea21ef05b05b5b0eb5ecdf0d3df1bb3f1bb3f8afb3f 13))) (by decide +kernel)
def Zfm : List Zj := Zm Ze 512 8 [0x3040281c040281e,0x1a3c02090281e,0x30402802090281e,0x190182802090281e,0xf0182802090281e,0x782802090281e,0x30402802041681e,0x30402826010201e,0x30402856010201e,0x30411014010201e,0x31b82014010201e,0x510182014010201e,0x190182014010201e,0x260182014010201e,0x1820140e0201e]
set_option maxHeartbeats 0 in
lemma Zmz : Zd Zg Zfm := capStep Zq (Zl 120 469 0 (Zb Zh 81 (unW 0x1b7c0dfa51df2e5c42df555c0dfb3fa3f5baf5612df4c0df7b3f722df94fbaf9fa21efeb0dadfeb5baf0d3df1bb3f1bdd0cf111dfc22df5ebbaf794f0d3dfab0df35d1df50e5b59b0df4d1df02bdf8b0dfe20001ff522dfe4fb3f097b0df700001ff594f0b42df5ce0df01d1df65b05b5b06b0df951df094f056dfb42df 16))) (by decide +kernel)
def Zfn : List Zj := Zm Ze 512 8 [0x182014010481e,0x18040805011b9,0x30081060650137e,0x98008104405010d2,0x3098040805010d2,0x3008a80805011ae,0x3040045404011ae,0x3040042c04011ae,0x3008100a0206b82,0x304004080206b82,0x30400408020907a,0x3008100a020687a,0x30400408020687a,0x30400408020807a,0x180408051007a]
set_option maxHeartbeats 0 in
lemma ZmA : Zd Zg Zfn := capStep Zq (Zl 120 469 0 (Zb Zh 76 (unW 0x2256f0223b22dbfdd1e282e28dcf40f1b2240fb91df0e240f511df14856fc1ff7f4c2b92b9634c2b0eb20200ab90306002b0f22df062e09c0df3a00001ff55b55b5c42df5b5 9))) (by decide +kernel)
def Zfo : List Zj := Zm Ze 512 8 [0x30400408490107a,0x3008a808050107a,0x30980408050107a,0x33180408050107a,0xd80408050107a,0x3a80408050107a,0x30400454040107a,0x30400494040107a,0x3042242c040107a,0x3008100a0203451,0x304004080209076,0x3098100a0210876,0x3008100a0206876,0x304004080206876,0x309804080501076]
set_option maxHeartbeats 0 in
lemma ZmB : Zd Zg Zfo := capStep Zq (Zl 120 469 0 (Zb Zh 72 (unW 0xaaf0e217edf0e2839f17edf66f213f2020e46df0b21efe86df5af0e0100b30001ff98f40f3e91df29b40f0e202f2200dbf02256f2200dbf0290df26b957df9b8611df256f56f9b08d91df26b240f8e7f2 11))) (by decide +kernel)
def Zfp : List Zj := Zm Ze 512 8 [0xc109804080501076,0x1b09804080501076,0xf09804080501076,0x3209804080501076,0x349804080501076,0xd804080501076,0x19004080501076,0x309918080501076,0x309804086101076,0x309804081c01076,0x3098044e0401076,0x30404c020401076,0x190184c020401076,0x304028020401076,0x30400408020907e]
set_option maxHeartbeats 0 in
lemma ZmC : Zd Zg Zfp := capStep Zq (Zl 120 469 0 (Zb Zh 57 (unW 0x213f920001ff94f51b221b21b21b21b222cf871df225a6df09f239f2239f2239f2274f4e20e074f0044f556dfe1fa70df1b21b221b22ba21ef811df22 8))) (by decide +kernel)
def Zfq : List Zj := Zm Ze 512 8 [0x3008100a020687e,0x30400408020687e,0x30500408050687e,0x30402802040687e,0x30400408020807e,0x304004082f0107e,0x30980408050107e,0xd80408050107e,0x2a00408050107e,0x30404c02040107e,0x3040ac02040107e,0x3040281c040107e,0x3318040805012f2,0x3008100a4206856,0x304004084206856]
set_option maxHeartbeats 0 in
lemma ZmD : Zd Zg Zfq := capStep Zq (Zl 120 469 0 (Zb Zh 41 (unW 0xf7ff7f640001ff22957df2dc0dfb7f94f5a6df51b2e274f00e274f06d0001ff278e7f213fdd1b94f529f66f0217edf2278 7))) (by decide +kernel)
def Zfr : List Zj := Zm Ze 512 8 [0x305004080506856,0x304028020406856,0x30400408e101056,0x3008b80a4201056,0x3040045c4201056,0xf04004084201056,0x2601804084201056,0x304004084901056,0x304004082f01056,0x3008a8080501056,0x300904080501056,0x30094c080501056,0x309804080501056,0x2601804e80401056,0x304005320401056]
set_option maxHeartbeats 0 in
lemma ZmE : Zd Zg Zfr := capStep Zq (Zl 120 469 0 (Zb Zh 43 (unW 0xe7ff4fd6edf6aedf993df610001ff14841f04fe1f40f8f91df14440f8e7f113fe7f1f4fd6edff7f176dff7f76f17edff7f76ff7ff4f41b94f56d0001ff66f0 8))) (by decide +kernel)
def Zfs : List Zj := Zm Ze 512 8 [0x304004540401056,0x304004820401056,0x304004a60401056,0x26018042c0401056,0x3040062a0401056,0x26018e0020401056,0x30404c020401056,0x2601828020401056,0x304388020401056,0x304028700401056,0x3040042c7401056,0x3040042c0421056,0x30980408050130a,0x3040042c04011ca,0x3040280204011ca]
set_option maxHeartbeats 0 in
lemma ZmF : Zd Zg Zfs := capStep Zq (Zl 120 469 0 (Zb Zh 55 (unW 0x4d0df94f25ed0001ff40f22cf256f56f28240f2fbdf281df17edf240f993dfeb256f94f27edf556ff7f0d0df194f2612df520001ff12f4f56f4d6df17edf35f140f241f04fe1f40f20a1df1440f2 10))) (by decide +kernel)
def Zft : List Zj := Zm Ze 512 8 [0x30403808020901a,0x30400412020901a,0x180408028b019,0x1b098100a021081a,0x32098100a021081a,0x190184c08021081a,0x3008100a028b819,0x190180408027181a,0x3230100a020681a,0x3070100a020681a,0x3009800a020681a,0x3008240a020681a,0x30411808020681a,0x30403808020681a,0x304004c0020681a]
set_option maxHeartbeats 0 in
lemma ZmG : Zd Zg Zft := capStep Zq (Zl 120 469 0 (Zb Zh 81 (unW 0x802df22660001ff22e10001ff22ebf2b28e40001ff2287c1f22866f2232b21ef47f331b21ef3171f0366f39f906df0b19196bc31ab90306cb10fd0001ffcb060493df00108b074f8b00ab0e0cf0001ff22e51df2 11))) (by decide +kernel)
def Zfu : List Zj := Zm Ze 512 8 [0x30400412020681a,0x3008100a650681a,0x30400408650681a,0x3008100a420681a,0x30400408420681a,0x230500408050681a,0x230402802040681a,0x190182802040681a,0x260182802040681a,0x102014051808019,0x5d008100a0208019,0x3d008100a0208019,0xf008240a020801a,0x30403808020801a,0x30400412020801a]
set_option maxHeartbeats 0 in
lemma ZmH : Zd Zg Zfu := capStep Zq (Zl 120 469 0 (Zb Zh 72 (unW 0x3cfdd300001ffdd920001ffdd36061f3109f5df7621ef36621ef4d33b1e86dfdd3dd36305d310fc6df3b532df33b1e86df74f3bd860df4af4af3b003b616aedf3b01bdf8d0df612df1b90521ef6d0df506df512df0521ef5d0df906df2af1ef7fcd1df22 13))) (by decide +kernel)
def Zfv : List Zj := Zm Ze 512 8 [0x300c640a021001a,0x3008240a021001a,0x180412051001a,0x3040042c041001a,0x3008240a021481a,0xf008240a021481a,0x30400634041e01a,0x3040042c041e01a,0x3040fc02041e01a,0x30402802041e01a,0x304004086d01019,0x30400408e40101a,0x304004091b0101a,0x30400408e10101a,0x3f008100a1a0101a]
set_option maxHeartbeats 0 in
lemma ZmI : Zd Zg Zfv := capStep Zq (Zl 120 469 0 (Zb Zh 83 (unW 0x6e0dfcaf1466f35ff4f4117edf1f4f0e133d3f13371f131493df371f16cedf3222df3275f194f255e0df194f2712dfd1f140f2920001ff140f21bdddd0001ffdd2b2cf0aedf40f21b520001ff2b2b022bcd0001fff4f8b2212f2bb50001ff002b8402df0aedf02b 13))) (by decide +kernel)
def Zfw : List Zj := Zm Ze 512 8 [0x25008100a7e0101a,0x25008100a9a0101a,0xe0081044050101a,0x380081044050101a,0x980081044050101a,0x130081044050101a,0x82444050101a,0x31e8059a0501019,0x300b9408050101a,0x6c008a808050101a,0x230090408050101a,0x38e004080501019,0x1b0700408050101a,0x38e80408050101a,0x3140f4080501019]
set_option maxHeartbeats 0 in
lemma ZmJ : Zd Zg Zfw := capStep Zq (Zl 120 469 0 (Zb Zh 98 (unW 0x13132c160e86df5af696df6b00001ff18261df20c1f1d6edfd6edf1362e1309fddfe86df3980df591dfe1f9f3df2f70dfd1f1140f27a1df14432c77f0e32c34d0001ff32c2e3e86df334e1df62200410df1e0821df14466f0422df56f4c1f56ff4f444d7df161df20c1fcccaf1012df110edd 15))) (by decide +kernel)
def Zfx : List Zj := Zm Ze 512 8 [0x30983808050101a,0x3128e008050101a,0x1804ce050101a,0x30980412050101a,0x31280412050101a,0xd80412050101a,0x4600412050101a,0x309804082d0101a,0x31c004085c0101a,0x309804085c0101a,0x1b09804081c0101a,0x3209804081c0101a,0x304005ca040101a,0x6c0400454040101a,0x190180454040101a]
set_option maxHeartbeats 0 in
lemma ZmK : Zd Zg Zfx := capStep Zq (Zl 120 469 0 (Zb Zh 82 (unW 0x4a1dfbaf40f2080df41f140f28a1df14b70df1b21b01b256f44d7dff21df0d3df2b1b52b522b008b74f0012f02b3c5d2b22b00e00df0012f07e1df2bdd0d21dfc9f2b9b08b00dfc02df52e2576f52c2f2e2bdf284d7df740001ff361df87c1f 12))) (by decide +kernel)
def Zfy : List Zj := Zm Ze 512 8 [0x260180454040101a,0x230400482040101a,0x304005cc040101a,0x3040063c040101a,0x1b040042c040101a,0x23040042c040101a,0x75040042c040101a,0x6c040042c040101a,0x3040f4020401019,0x1b0404c02040101a,0x230404c02040101a,0x320404c02040101a,0x30415402040101a,0x3040fc02040101a,0x1b0402802040101a]
set_option maxHeartbeats 0 in
lemma ZmL : Zd Zg Zfy := capStep Zq (Zl 120 469 0 (Zb Zh 64 (unW 0xbd0df506df2922df7e0df1494f2822dfbe0df113f66f722dfc70df531df2c80df1b12331df125e13e310b23180df1b40f2981df40f2b80df1b9f3df2d1f9f3df261f14440f2091df1a80df35fe1f9f3df25a1dfbaf40f2 11))) (by decide +kernel)
def Zfz : List Zj := Zm Ze 512 8 [0x230402802040101a,0x540402802040101a,0x320402802040101a,0x1820ba0401019,0x18207a0401019,0x182002670101a,0x190182802090281a,0x30700412050104a,0x1838120501086,0x307004120501042,0x180412055280a,0x30700412050d00a,0x180412a60280a,0x30403812040280a,0x183812900280a]
set_option maxHeartbeats 0 in
lemma ZmM : Zd Zg Zfz := capStep Zq (Zl 120 469 0 (Zb Zh 148 (unW 0x78fb20001ff54ffdfc1f5b5bc1f842df5b25bc1f5b5b961df1b8c1f04ddf13f25d9f5e02df05b86b13f5b1e04b861df1bb3f22c50001ff5312df08b8b0e5df500882e0761dfd20001ff4d0001ffdd5b78f820001ff554bdf0e5b542df25b661df030001ffa2fcc0442dffd0df130001ffda0001ffe4fb3f0988f50e276f5c2f252e2bdf2be134d3145f0e11e32e10b2323f6f2ae13ac3145f0e11e32e10b26a3df323e12df2f10001ffed0df94f2c22dfdd0df66f2b22df130001ffcd0df506df2a22df 25))) (by decide +kernel)
def ZfA : List Zj := Zm Ze 512 8 [0x18388a090280a,0x1a9c02090280a,0x30403802090280a,0x31b83802090280a,0x190183802090280a,0xf0183802090280a,0x620183802090280a,0x783802090280a,0x18201c090280a,0x18201c090200a,0x18201c010480a,0xc100e0480a,0x18281c0104816]
set_option maxHeartbeats 0 in
lemma ZmN : Zd Zg ZfA := capStep Zq (Zl 120 469 0 (Zb Zh 152 (unW 0x1e0df3671df5daf51e5b01b5bb42df1b471dfeba30001ff0e2527c525250f0e521b204fc42df3535371df5daf555d25b5b59b50e5bc42df5b35b271df5ff1df1e52522e5351b071dfc0f630001ff2828c1f250e20e5df5025e5fc7f2c32dff61df5230001ff55b5b8ba42df5b21e5be70dfe61dfbf1df0dcdf2d61dfaf1df02bdf2c61dfdaf55bb3f8b2242dfb61df8f1df50d5df2a61df0cf82555b5d0001ff2621ef2621ef1b55b86b05b5b4b5b78f0cf55b942df5b20e5b 24))) (by decide +kernel)
set_option maxRecDepth 16384 in
def Zve : List Zj := (((((ZhS ++ (ZhT ++ ZhU)) ++ (ZhV ++ (ZhW ++ ZhX))) ++ ((ZhY ++ (ZhZ ++ Zia)) ++ ((Zib ++ ZeJ) ++ (ZeK ++ ZeL)))) ++ (((ZeM ++ (ZeN ++ ZeO)) ++ ((ZeP ++ ZeQ) ++ (ZeR ++ ZeS))) ++ ((ZeT ++ (ZeU ++ ZeV)) ++ ((ZeW ++ ZeX) ++ (ZeY ++ ZeZ))))) ++ ((((Zfa ++ (Zfb ++ Zfc)) ++ (Zfd ++ (Zfe ++ Zff))) ++ ((Zfg ++ (Zfh ++ Zfi)) ++ ((Zfj ++ Zfk) ++ (Zfl ++ Zfm)))) ++ (((Zfn ++ (Zfo ++ Zfp)) ++ ((Zfq ++ Zfr) ++ (Zfs ++ Zft))) ++ ((Zfu ++ (Zfv ++ Zfw)) ++ ((Zfx ++ Zfy) ++ (Zfz ++ ZfA))))))
set_option maxRecDepth 16384 in
lemma Zu : Zd Zg Zve := (Za (Za (Za (Za (Za Zoy (Za Zoz ZoA)) (Za ZoB (Za ZoC ZoD))) (Za (Za ZoE (Za ZoF ZoG)) (Za (Za ZoH ZlW) (Za ZlX ZlY)))) (Za (Za (Za ZlZ (Za Zma Zmb)) (Za (Za Zmc Zmd) (Za Zme Zmf))) (Za (Za Zmg (Za Zmh Zmi)) (Za (Za Zmj Zmk) (Za Zml Zmm))))) (Za (Za (Za (Za Zmn (Za Zmo Zmp)) (Za Zmq (Za Zmr Zms))) (Za (Za Zmt (Za Zmu Zmv)) (Za (Za Zmw Zmx) (Za Zmy Zmz)))) (Za (Za (Za ZmA (Za ZmB ZmC)) (Za (Za ZmD ZmE) (Za ZmF ZmG))) (Za (Za ZmH (Za ZmI ZmJ)) (Za (Za ZmK ZmL) (Za ZmM ZmN))))))
def Zic : List Zj := Zm Ze 512 9 [0x3008100a02038f9,0x1020140410030f9,0x60a008100a02030f9,0x3040040802030f9,0x601020140406038e5,0x3008100a02038e5,0x601020140406260e5,0x601020140421030e5,0x1020140410030e5,0x628008100a02030e5,0x3040040802030e5,0x3008100a020347d,0x3008100a020313d,0x60102014040603831,0x60a008100a0603831]
set_option maxHeartbeats 0 in
lemma ZoI : Zd Zg Zic := capStep Zu (Zl 120 808 0 (Zb Zh 560 (unW 0x9a0500a9020f07dc0020f060e0c0f62e00e7aa090705009020f060e020f079020f73c0001ff62e07000e70b8b98b9638b054fcb0600903060cb08b08b08b1e0ab08b0cb3600cb00ac3b7b6967b7b3b0acac0600907b06007b07b0d0f61e0ab0903ab60cb006d008e13311b0e11e32e10b2323880df22e1f0f06f7e193a5fa041ef9041ef2c103d6f6065041ef8be2fe2f095fd0f0e61563df31e635d101003c47df06186f0b80df3b9691100b0601008dab8d09044f31611db109b31ef9b31efdb9db0135041ef47f334041ef113963113038b00e33af0e320201a7df3041ef9a31efe2f001100d0f6d0f0112e03008e2df0014c2b92b9634c2b0eb202008d4b31efab9ab0306002b0cc0780df60e0ab2b230001ff30600ab0ab01d2df922dfab02028d4b31ef002b00b060e00bf08041ef105d0c80df600100a22df1e099f008e133d9b13c0e10e323f9b2e151f2c6f39b3080df21e158fac1e1253df2e1ebfb6364b66b32d18b323f691f7041ef6041ef623f4b1b62c6f5d66dab061faf3faf0068c35d131eaf0b636eaf610b90f3b36fb11fb0b39ffdf68c10b6d70df8c0bfb1b3161db1ab61243dfdbdb14c2b3bb6bbbbb6b4c2b23c23bb23f6b2b80f4c3c63bb23f6b20b2b2cc2f70dfbb6b226bebf32bbb24c2bea2dfab4c62b822df22b 61))) (by decide +kernel)
def Zid : List Zj := Zm Ze 512 9 [0x3008100a0603831,0x3008100a0203831,0x305004080503831,0x1804080503831,0x6010201404061d031,0x6010201404060f831,0x3008100a020f831,0x6010201404062c031,0x60102014041203031,0x60102014041003031,0x601020145e0203031,0x60102014340203031,0x601021a80a0203031,0x601678100a0203031,0x601138100a0203031]
set_option maxHeartbeats 0 in
lemma ZoJ : Zd Zg Zid := capStep Zu (Zl 120 808 0 (Zb Zh 458 (unW 0x369673e0f9c31ef8c31ef00e670eb66d6ab600e63696766360076ab607063f350001ff66d9b31ef34d31ef4d31ef066d6d661f2d0a2f7603b48f60700709debf00ab0e0cc080f7cf762e07088f4e0cc3b32f64d2d007cf762e09d7088f00cb2e03b6037f86fe041ef093b7693b06c850001ff997000e9cc3b17f63101ef0c008fd041ef03c2d0048f7609daaf0070cb2e0a16fa069fc041ef6b31efdc00a7c6f6c6f6e0cc3b969633b0eb1b0600903ab06009062f0d0f61e088fabdc0903600ab0a020f0aa09020f061e0dc009020f7d0f6d0f1e0dc0e07007a9a01bf020fe6fb041ef2d31efdc006c96c05a0001ffa0764e01b1ba1b6d0d6dd3f68ff0fada93f6daddce5fdce3febdc04fdc90fab3ceb6db2fabaab05d962f3b969ab06d6633b0ab068f062f3c06090e5f006f60e090ab3600ab00ea05d3b969633b03ceb060ab01b9ab0a3ab06d6ab05d09061f07d60e0903600ab0a00ea0aa76d957330001ff0aa76d020f7dc020f7dc720f7dc020f7dc0dc0dc75f0001ff6ddcdc0e090a6d0e020f7dc07 49))) (by decide +kernel)
def Zie : List Zj := Zm Ze 512 9 [0x643008100a0203031,0x62b008100a0203031,0xc100a008100a0203031,0x1e0a008100a0203031,0x608008100a0203031,0x10e03008100a0203031,0x3203008100a0203031,0x6a03008100a0203031,0x1e03008100a0203031,0xf008100a0203031,0x60805004080203031,0x304004080203031,0x300858080503031,0x3008100a0290031,0x3008100a0203289]
set_option maxHeartbeats 0 in
lemma ZoK : Zd Zg Zie := capStep Zu (Zl 120 808 0 (Zb Zh 496 (unW 0xad31efa769672d0aa7600907ab0603101ef0700e70707cb0001ffaba09037600cb07a70aa769673b0aa76009076d0600700e7070775fab20f09ab036d6000b077ac3b7b0907b6967b7b3b0acac0e06838df07b07b00abfabdc07b60e090300ab60e06d004db1faa7351f3ac51f3a731b350f4d37ac337a7b0faa0e7a7f5ff30001ffaa1b33af430001ff37d0e37a7331b3b1f3ac0e3b0f33c77d3aa6af3a337330d372d53faa730d33b30c31ef7ac0e353f7a0e7a7a7d4fbcfaa2d3ad0e33c0b37a7337cdffc31ef766d30d2d02db90001ffa03b33b1141ef3b707a1b3ba2d02d33b8ba67357fec31ef0141ef3602d323f00e623f7016fc6f150001ff66d6ab60668b62d72d66d2d08af03b03b3b706c9f5f3b830001ff2dab2d003b8b3b2d72d6962d0037f7909706ce40001ff999b31ef9b31ef09b31ef8b92d9a66dac6daa3fad7351f01b3c1bac34d71be3f0a7ae3f840001ffa61fcbcb080f4c0001ffb40001ffcb3a33b0e3d3f30c31ef37d3f3ac9f3a3373050f6d3adf0f0d3fe40001ff033b3b766903b0bbf00996c70250001ff9900e92d94d3b366d33635f062f38af703709a31ef7af3a0e3f041ef3 54))) (by decide +kernel)
def Zif : List Zj := Zm Ze 512 9 [0xc260102014041203045,0x60102014041203045,0x613008100a0203045,0x3008100a0203045,0x60e008100a0203851,0x3008100a0203851,0x60e008100a0203051,0x3008100a0203051,0x3008100a02032ad,0x3008100a020328d,0x3008100a020385d,0x3008100a020f05d,0x6010201404120305d,0x6010201404100305d,0x6010201492020305d]
set_option maxHeartbeats 0 in
lemma ZoL : Zd Zg Zif := capStep Zu (Zl 120 808 0 (Zb Zh 534 (unW 0x2cec3b32f6cd4d3b00ad06cd6bcd0a1f3e31ef004b009d4b024f00cb2e03b68c03ccdc47df3141ef0992c3b7b66b3b06c994b001e92cec3be5f6cd2c0838df8e31ef02141ef04d3b00d3f06cd6bcd09d24f04b00cb2e05d3b9bb6bbbbb6b3b03c1b0bbcd6b09ab030a1f3e31efbb6b009061f07dbb6b0024f0bb09030abbb0ab06b6b4b4b5d3b9bb6bbbbb6b3b03c1b0bbcd6b09ab030a1f3e31efbb6b009061f07dbb6b009030abbb0ab06b6b4b4b0b8b98b96bc38b01bcb0600903060cb08b08b0d0f8b1e0ab08b030cb60cb002e1672f34e12e31ef111b1636cd01ef61e10b2d111ef62116b0f211bc3e1ab1e1aa76d595f574d32feba4da76d54d5d20f76d53cd4f0e81e31ef820f4e8550f80e5cbaaf7720f883c555a31ef5595fd1f5eb58bf20f55a31ef1e892f1e31ef5a31ef58864f5eb1b51b595f5590f64feb1bb0feb580f590f87f53feb51b53cc50001ff0e81e31ef8ebd7f2e85eb80e53cf6f520f20fa850f555a31ef5595f93f53c541f53f5d9f555a31ef92f1e31ef5a31ef8a0001ff588a3f5593f0b0c0bbc1d0c1b0bcb42f32fcbb1fbccb0b32f7d0c97fbcd3fc0fcb03f0b9a31ef03f0c03fbc9d03fcb03f3c3c0b5d35fcb9e0001ffbc0ccb7dcb0c790dfe11df03f800001ffad0b4d61f80f93fbcbc5d3cc0f93fcbebb0ff0f17f45f03f1bebeb03f9d4d8d0001ffcbebcbc90dfe8f0b0b1bbcd041ef64f90f0bcbcbd3fcbbccb9a31ef9d50f03fcbe5fcb0cb0c0b0b32f42fdf0dfcb 68))) (by decide +kernel)
def Zig : List Zj := Zm Ze 512 9 [0x6010201434020305d,0x601022b00a020305d,0x601250100a020305d,0xc10010b0100a020305d,0x1e010b0100a020305d,0x721008100a020305d,0x608008100a020305d,0x1a403008100a020305d,0x3203008100a020305d,0x1e03008100a020305d,0xf008100a020305d,0x3009cc0a020305d,0x6080085808020305d,0x30400408020305d,0x30500408050305d]
set_option maxHeartbeats 0 in
lemma ZoM : Zd Zg Zig := capStep Zu (Zl 120 808 0 (Zb Zh 481 (unW 0x9ac3b7b6906d667b7b3b0e0acac06838df07b00ab07b07b60e090e0ab30ab6006d004de3facac7b39b33d9b37b9b31b33cac37b33d9b7b3d7bb0f3d1e7b9b7b9af3d1b3d7f850001ff337b7d39b3d7b0e31b344f37b3d7b3a1f3e31ef33c7b09f33d7b24f0e39b332f3b96967b33b0c0fb90001ff06cd009ab034b4b004b04b04b4b04b04bab09030e04d31ef4bbb4b03eded37b7b3b2cacac7b3cded33bac37b3ed332c7bed1e7bed7bed7becfed3b337bb0f336f0b33ed7b334f5141ef7b64bed6b3ed7b3b03b2caccd03b33b3bed4b07bed8b3b3b03b33b8bed3b7b3b6cdcd6b82f82f0b1fcd017f3b3b03b82f3b4b06c8b93b3bab3b003b3b8b82f3b7b3b66b62c3b00cccd6b90994b06c8b97e31ef7e31ef098b93b9ac64b3d6b7be3f50f70f7b4141ef3cd9bcd01bac3d33c4b1bb0f07b7b3d6afe8fab98f05d19fd9fcb33d3b9364b7b6b67bb1f03cd6b7bab3034b07b33f041eff041ef01e33b37bed7b332ccd3a1f3e31ef37b35f3ed7b24f2e303c4b70f342fcda1f0560001ff033b3b7b68c66b062f3b0cd094b996c4b09901e941f210df3b041f06cd6bcd3bf0f6cd006b0e04b09d00ab0e02c72f041fcdc61df066b0e0c4fdfc4fdf0e04b5e0 56))) (by decide +kernel)
def Zih : List Zj := Zm Ze 512 9 [0x60102014041003149,0x601298100a0203149,0x3008100a0203149,0x3008100a0203351,0x601048100a020382d,0x3008100a020382d,0x3008240a020382d,0x18040a020382d,0x3008240a020302d,0x18040a020302d,0x3008100a0203489,0x3008100a020348d,0x3008100a0203245,0x3008100a02031d9,0x60a008100a020315d]
set_option maxHeartbeats 0 in
lemma ZoN : Zd Zg Zih := capStep Zu (Zl 120 808 0 (Zb Zh 536 (unW 0xcceb001f00ae31ef6f31efa141ef001b00eb2e02e1bc01f3e16f31ef0e11b101b001f1e18b08b01101b00e1cbce10e72f3e15f31ef0e11b10a8f072f1e18b0d0f8b0110ae1df00e1cb2e14f31ef1cb1e1aa769670b09141efa7600907ab0608141ef0700e707071041efab1041ef09037600cb07a702e1636e1ab103c4fdf0618141ef0e10b060110ab00e1263df8e11beb7bc7ff6fb0f61f7be3f6af62f90f7bad17f88bb2e896f0e84c0001ff49f90f7beb0001ffc30001ff4b4bbb881b93f7b42f632f5ad67b7b7df6fc7f80f7bc0f6eb566afb90001ff67b1ebb6b6f88bb8e896f0e856565ebf64b4bbb881bf0fb2f06f98f62f54f660001ffe8ffbfd3fa7f93f62f330001ff88da0001ff2e8d7f98f0a0001ff36f45f9af0ebb81b35f5a3f6e5f553f661f5f0f98f45fd1f5b1f6eb56fbf44f6554f6eb66330001ff8829f2e85656568f60ebb81bf6f550fbbbb6bd3fbbbb6b7d98fa7f75f545fbbbb6b6fbfb1f65f5fbbbb6b6330001ff8829f1e818f2f31ef2e856568853c66b4b6b8565656bb6bb5656bb6bbbb6bb518f2f31ef0e866b2c0b36ec6ec30bcbae31efbc362e31efcb62c636ec66cb0eec3ec6ececcb653fec0b6362e31ef6eccb0e6ec6db31ef3b36fb68c33bfb1b3c36a501ef8c6fb6368c662c8cfb8c38c60e8c65d8c8c63661bcb0e68c6db31ef6fb637b31ef3362ca501ef1e68c1e6db31ef68cfbf71dfa501ef8d7141ef6141ef8c3b36fb3bfb6c8c3b8cfb60b8c 68))) (by decide +kernel)
def Zii : List Zj := Zm Ze 512 9 [0x3008100a020315d,0x6010b0100a0203255,0x3008100a0203255,0x60102014040d03062,0x60800810040d03062,0x608008100a0206862,0x3008100a0206862,0x304004080206862,0x304004080501062,0x1820020401062,0x60102014042003492,0x6080081004120301e,0x60102014040d0301e,0x60800810040d0301e,0x1e010201404100301e]
set_option maxHeartbeats 0 in
lemma ZoO : Zd Zg Zii := capStep Zu (Zl 120 808 0 (Zb Zh 269 (unW 0x8d69f67f72153f122e6f0bf7245d7d4227e6f0bf1c85df0f4482e6f0bf724ccd9f4286f069f20b1843df1b227d252527d0e5262f2560001ff50feb5ad57c227c527c52e206f252270f50250b50001ffb9f268f2e24d5dadf0f64f2a2f04f5c45f2e3fc50001ffeb5a3f5a2fcce3f97f7d1b42f860001ff42f5c287ff5f2860001ff91b561f545f27d9c61fccccad4d70f1e2af1df2e6f0bf0c15d7d22e6f0bf0c15d433df40b8b0b8b1eec8b0ae31efcb06f31efcb000b01d0ec008b08b0d0f8b1e0cc00cb8b0cb0cbcb2e02c02c01decae31ef006f31efcd0a1f3e31efb141ef0ad0e024f0e0cd00b8b0b8b0bbc01f8b0ae31efcb06f31efcb000b00c001f008b08b08b1e0fe1df00cb8b0cb0cbcb2e0 35))) (by decide +kernel)
def Zij : List Zj := Zm Ze 512 9 [0x6080081004100301e,0x6010201404200301e,0x3008100a200301e,0x6010201404290301e,0x1e010201404290301e,0x1020880a020301e,0x613008100a020301e,0x625008100a020301e,0x1b008100a020301e,0x32030500408050301e,0x3008100a024b01e,0x6010201404210901e,0x6010201404100901e,0x3008100a100901e,0x601048100a020901e]
set_option maxHeartbeats 0 in
lemma ZoP : Zd Zg Zij := capStep Zu (Zl 120 808 0 (Zb Zh 210 (unW 0x991df665c5c2d0001ff4b066b18f80e0b004f46f88f5c23b8d2b0b6b0001ff0b4c4c0b0ba0fa0fec8c055f3b4c4c0a4f0b64fccb2fe8f70b9720001ff05c682df766b001c80a0dfb22dfa4f60f7069f67f9ccf1e202b002f002f0e0545df0010b2f01b02f001078d769f1c867f2d78a63df8f0df2771c803fe6f0bf7861f80f44f2200b20df06020e067f0080f0d3f60010408d69f67f7211b128d769f67f1c81c43df1822022c22df69f2b6c20b20b0e267f0b1c286f1221b85f20e41c0069f0b1c813c488d69f67f721cc743df12 26))) (by decide +kernel)
def Zik : List Zj := Zm Ze 512 9 [0x601228100a020901e,0x60e008100a020901e,0x613008100a020901e,0x608008100a020901e,0x628008100a020901e,0x1b008100a020901e,0xf008100a020901e,0x3008240a020901e,0x3008105a020901e,0x30089c08020901e,0x30400408020901e,0x190180408020901e,0x30081038050901e,0x30500408050901e,0x3008240a024501e]
set_option maxHeartbeats 0 in
lemma ZoQ : Zd Zg Zik := capStep Zu (Zl 120 808 0 (Zb Zh 217 (unW 0xc91df6523f5d32df6a1fbb05c2b965b20551a0df05dcc5c3b00c32df6adfc008b2df762e02100001ff2005c55f255f0d4f004b0b0b60b00b00b3b5c0b9ce0001ff11f0b0ba0f20b4d6eb97f20810001ff5c1f0001ff27de00001ffae0001ff739bcbf440001ffcceba236646f605c5c01f36b66a0f0be10001ff6a0f05c1e0792df11f9c2bf9c81ba91dfa0fa0f520001ff6a0f05c00eb2b00092df0bb0b83df0e9c89c80ba2f30b230001ff5c234c2b0b0b6d0001ff735a0fa0fa20e0bb20001ff01f0b05c0041f001f2e0a5f65cd82df60d6fe2fec05f0229c9f0df0ba20001ff0882df09c921dfcc230001ff093f20f0e82df92fb83df34f0cf04c582df7 32))) (by decide +kernel)
def Zil : List Zj := Zm Ze 512 9 [0x3008100a025781e,0x6010201404101081e,0x6010201434021081e,0x601020b40a021081e,0xa203008100a021081e,0x3203008100a021081e,0x3070100a021081e,0x3008240a021081e,0x608008100a020681e,0x3008100a020681e,0x30400408020681e,0x6010201496020801e,0x10201434020801e,0x601020b40a020801e,0x601048100a020801e]
set_option maxHeartbeats 0 in
lemma ZoR : Zd Zg Zil := capStep Zu (Zl 120 808 0 (Zb Zh 200 (unW 0xe91df668d8c8c4b966b18f008d8ca0f4b002bfcc9af6046f08d006a0001ffa6f09ab090e070f4c8d93b73c3c3b0f87f23530001ff5c29f2d3f320001ffbc0001ff739bacf330001ffccec0001ffa7cf30001ff293f4df0f387fc7f5c234c2b340001ff92af766ba23c9cccccfc0001ff1c8daf854f70f1e2bbf2e0001ff2d91df55b65b91f5b0d1f2b5b5bbb5b992df25b0c83df5b55bb5bbb85a31ef691f505995f892df25c83df5592f7860f98f91f2b72b23bf91f2b72b232cdf91f24b722bf60f91f0e278d91f3b4ce52df4c7335c46f65c65c25c2b96766b6b9c61c8 28))) (by decide +kernel)
def ZfB : List Zj := Zm Ze 512 9 [0x601138100a020801e,0x60e008100a020801e,0x608008100a020801e,0x628008100a020801e,0x51008100a020801e,0x35008100a020801e,0xf008100a020801e,0x3008240a020801e,0x30400408020801e,0x30500408050801e,0x3008100a021001e,0x180408051001e,0x3008100a022b01e,0x180408052b01e,0x3008100a021481e]
set_option maxHeartbeats 0 in
lemma ZmO : Zd Zg ZfB := capStep Zu (Zl 120 808 0 (Zb Zh 307 (unW 0x4c380feb8d2b33b77f0ba2b4c93b766b204c3c1c84c2b32b8c632b2530001ff2320b2b8cdc0001ff636620b2b2cc24d60e21c62332b8c636620b6b96766b2061c84c2b4c4c2b85f3c85f2b41f2330001ff20b20b4c2b4cdf0001ff3b350001ff3b85f20b4c2b25d23ceb0e21c4c24c4c0f9f4c2b04c3b850001ff3b85f20b4c2b4c93b766b29c4c762df1c82a0df98d2b03b68c00b7d3b7693b00e905d3c306f8d2398fd7f940df2020001ff1c0001ff739bbc0001ff330001ffcc462dfa21bf91dfa2f60ccf8d2b090cfa0f192df5bbb9209d83df9bb86050f8d2b03b77f0b3b73520b4cd52dfa2d70df66303eaf066eaf6eaf0b357f6beaf26616f3bf3bf4c607d8d2b0977f0b3b36cdf291bf32cdf986a5f8da40df69e2f98c45f70f8d06f1b292d22df9a21df4c362df8d920f9992fd83df9e0f8d46f46f29 40))) (by decide +kernel)
def ZfC : List Zj := Zm Ze 512 9 [0xf008100a021481e,0x3008100a780101e,0x3008240a780101e,0x3008100a490101e,0x3040100a4b0101e,0x3008240a4b0101e,0x3008100aa50101e,0x3008100a2f0101e,0x601048100a1a0101e,0x60e008100a1a0101e,0x628008100a1a0101e,0x19008100a1a0101e,0xf008100a1a0101e,0x3008240a1a0101e,0x3008105a1a0101e]
set_option maxHeartbeats 0 in
lemma ZmP : Zd Zg ZfC := capStep Zu (Zl 120 808 0 (Zb Zh 262 (unW 0x22b2211f1e081b4a1df260f2b022022e0f83df0e0860f2b0e272549f9c0001ff20b3e260ff6edf60f22c4f200a6f60f00a6f60f0a5f60f20e2fb21df60f0e202092ff83df430001ff60f2026b18ffe1df00b0b04f64c2b00782df766b0b05c00a009c0e084f1df05d6f0b70f504c2b00880766b0a1e0c2f50e082a1df55b70f5b0f50001ff2b006006b2df0e05b0093df008d6f2a5fdf70f70f05f070f05f1e070f05f1df00bec0b64f64c2b00b82df766b05c06b9c004b8920001ff58f1df0523f5a0f5e0f60492df2b00500cd65f0050e0808400001ff0523f50b5e0f604c2b00578806b0cd65f6b0e06b8380feb8d2b33b77f0b3b73520b4c572dfa2 32))) (by decide +kernel)
def ZfD : List Zj := Zm Ze 512 9 [0x304004081a0101e,0x3008100b250101e,0x3008100a7e0101e,0x3008100a9a0101e,0x3008100a470101e,0xf008100a470101e,0x3008114c050101e,0x3008124c050101e,0x3008124e050101e,0x601228105a050101e,0x628008105a050101e,0xf008105a050101e,0x30081060050101e,0x81044050101e,0x30081044050101e]
set_option maxHeartbeats 0 in
lemma ZmQ : Zd Zg ZfD := capStep Zu (Zl 120 808 0 (Zb Zh 274 (unW 0x29292726b20220099092202286397f29292e0001ff202020ab0306090b30001ff0cc058f6020e022b29b726b0e2725a4ba7f2f22df224b828222b2234f734f252211f5b2df2aa0f22bf22a5f20d6f11fe2f2bf34f27202bf3bf3bf2802726b0281e01c0e0216f2726b0285e089e1df05d6f2b08766b70f50800a001c739df7093df50060f2b0e2725f30001ff4b2df20b2e260f2b02a2b002726b4e085d0272f60f2b0226b6b002726b0065f2e08110001ff0260f2b0224c2b002726b8d21e09c0e083bf3bf260f2b0288002726b4e0860f2b1e2729b820001ff3b2df2d22df3e2 29))) (by decide +kernel)
def ZfE : List Zj := Zm Ze 512 9 [0x300810b8050101e,0x60e0081038050101e,0xf0081038050101e,0x30082438050101e,0x3040045c050101e,0x3009e408050101e,0x6080082408050101e,0x32030082408050101e,0x1e030082408050101e,0xf0082408050101e,0x300a6408050101e,0x30092808050101e,0x30094c08050101e,0x60e0085808050101e,0x6080085808050101e]
set_option maxHeartbeats 0 in
lemma ZmR : Zd Zg ZfE := capStep Zu (Zl 120 808 0 (Zb Zh 259 (unW 0x451df0ad6b70f2a72dfcda1f0c9f351df04b56be92df0a1f92f3e71df636b96793320a501ef66b8c6684cdf664b863b3b7666b0d92df20096b98c94b89560001ff632b967e39df336b0066b5c5c65c5c64b861b52b5572b555b5252553535518f5251b34f2b52b52b6b2b518f9a1df2b52b2b6b2b60f0b11fa62df818fd2f8a1df2526b70f2529b8193df18f0e5757f2b68986b52096b9cd96b890e29b2270f529b9b206f0d2f5f20f0001ff3e27a1df620cc2005b0bb265f0e0302bf72df0e234f734f25265f3232c21dfd72df0552092f3222bab0e2726ba6f20211f03b4b4c24c23b224b82 29))) (by decide +kernel)
def ZfF : List Zj := Zm Ze 512 9 [0xf0085808050101e,0x300b9c08050101e,0x300ac008050101e,0x60e0089c08050101e,0xf0089c08050101e,0x3009e808050101e,0x30711408050101e,0x39400408050101e,0x35380408050101e,0x60a0700408050101e,0x6080700408050101e,0x6370700408050101e,0x62030700408050101e,0x32030700408050101e,0x6a030700408050101e]
set_option maxHeartbeats 0 in
lemma ZmS : Zd Zg ZfF := capStep Zu (Zl 120 808 0 (Zb Zh 214 (unW 0xe70df431df2b516f557f6b2f62df692f3331df2b52b560f0b2b62dffc92f793df680df1b05528d092f3131df552eb2df92f693df031df2825255a1c2df8729df593df3a0dff21df6a2df5592f33bf3bf8958766b205a901c997493df591bf58716f66b205a901e9895a31ef2b95f7a2df920e98393df5922b227211f11f6b64b5c5c1c6222b2272e0f52325c5c330e29af2595f2e0f65c92f3a2f226b22723226b006605c5c6cd01ef280e27226b226b0990936cdf282551df32b3b37ed7b320bcd3a1f533 25))) (by decide +kernel)
def ZfG : List Zj := Zm Ze 512 9 [0x1e030700408050101e,0xc4030700408050101e,0xf0700408050101e,0x30980408050101e,0x31580408050101e,0x31280408050101e,0x6080500408050101e,0xf0500408050101e,0x32200408050101e,0x32000408050101e,0x32800408050101e,0xf0400408050101e,0x31b80408050101e,0xa2031400408050101e,0x32031400408050101e]
set_option maxHeartbeats 0 in
lemma ZmT : Zd Zg ZfG := capStep Zu (Zl 120 808 0 (Zb Zh 274 (unW 0x2b52b5a5f60f11fe20001ffe2f3bf2b936cdfa5f32cdf74ddf2b0e26b26b2211f01ceb2df07f222b22ed25224c7df72252d4fa2850001ff200f3e200f2b2e26b60f229b29b020d4f0800001ffaf0001ff280e22b229b726b0e27250a3fa2132df283e2726b60f22a22029099280e25a0df32b3b3520b333b83edf73353b32df34a0df062f6d219f70f07bf91f349f000f2b3b93b9366bc9f208e0001ff8dfc3dc3b04c3b3b840df920001ff3b20f836f3b3b7666b0208e0001ff8d90a9099740df932df99891baf0df4c2b1b968f66b01f1b9b33f9b0b7f03d20001ffdcfe0001ff0110001ff7f0001ffa00001ff5c7b2df320f8b00001ff85da2f792df731df52b0e5b7edf258a2df52a531e5749df72a93df55970df631df52fc92f993df531df2b82b537cdf2a8a9edf893df 38))) (by decide +kernel)
def ZfH : List Zj := Zm Ze 512 9 [0x33d80408050101e,0x33200408050101e,0xd80408050101e,0x4580408050101e,0x4680408050101e,0x30403808050101e,0x30082520050101e,0x300824f2050101e,0x30085812050101e,0x30089c12050101e,0x3009e812050101e,0x30091412050101e,0x30500412050101e,0x30400412050101e,0x31400412050101e]
set_option maxHeartbeats 0 in
lemma ZmU : Zd Zg ZfH := capStep Zu (Zl 120 808 0 (Zb Zh 375 (unW 0x1b62b956868a5f76205d6f01e618f6839edf539edf5c0fea1df2b0e22c0001ff252270f5b0250a00001ff3c2df2732df28287d593df227c226a0df0eb60930bbfaf0030991f5b00600305b1df534f2b5b65b5b07f5b205b2c2df5b05bcc5b9493df5b9891b622b225b2e0f60605c5cbb632dd0001ff622b225b28282e0f60605c5c663282822cf050f630905bcd7b300cd0a1fbb0301b5557f2b655b5209cd0995bb89ca1df55b3a5f5b609f2b0e5b5ba2df5b20a4f5bfaf7bbb5b05b293df5b5bb5bbb851b831df282895f1e270f5025b00001ff1c2df2632df92f28c0f193df0e200f2b72b5572b0a272004ca0705002b057eb50e000f2b72b5572b2a27252b4ca373520b2b2577d50e24c4c2b4c2b02f68f02f2b0560001ff202004c4cff0001ff0c30001ff002f002b097f0a3f082df0e02b229bd6f9b05c5c0e6282895f2e8f62b955b20501c0e6 42))) (by decide +kernel)
def ZfI : List Zj := Zm Ze 512 9 [0x33d80412050101e,0x310180412050101e,0x190180412050101e,0x350180412050101e,0x940180412050101e,0xf0180412050101e,0x780412050101e,0x304004082d0101e,0x180408300101e,0x304004081c0101e,0x1820022e0101e,0x30400412040101e,0x3040042c040101e,0x3040044e040101e,0x30403802040101e]
set_option maxHeartbeats 0 in
lemma ZmV : Zd Zg ZfI := capStep Zu (Zl 120 808 0 (Zb Zh 384 (unW 0xa31df52525fbf21e59b55a535f9f56a2df55728df72d93df550e29b6b9b6b9b05f72e0f9b6b3325c5c32e2751df3321b23cf37cd9b9b3a1f9b9b000001ffe92df32c1df5525255729b29b59b59b9b39b5c93df5518f9b9b11f220d252e9b2c7f65f2b6f0d0d59b9b2211f2100001ff235f52d3f9b9b265f265f2cb0001ff0e2a0e205f7229b2330e2a272557229b27252c7fa37352daf22cc573cf522d40001ff0e211f211f0e2828270f7029b700001ff7c2df2a2bf2822d3f1b1df2b555b2b22af25b252bf20001ff6c2df35b352a0f2b2a93df52200f2d3f0b1df34f2b5b2b52b52b02b220d4f2b810001ff5c2df2b82b2893df2b70df2bfb1df62b5b2b57f2b632b02b223f0bb2bbb6623f16f32f70df2beb1df62b5b2b2b82b857f2b632b02b223f0072df2b0e623f2b18f2b816f3253ffa1df2b5b2b2b52b60f2b02a0f07d2b320001ff04c2dfa0f2b82b82b793dfd2f22780df0cb1df605b2b0bb0e028d2b0030590df6ab1df62b95a5f5b62050bb6655 47))) (by decide +kernel)
def ZfJ : List Zj := Zm Ze 512 9 [0x30402802040101e,0x30411002040101e,0x190002040101e,0x31b82002040101e,0x33e82002040101e,0x33202002040101e,0x510182002040101e,0x310182002040101e,0x190182002040101e,0x350182002040101e,0xf0182002040101e,0x260182002040101e,0x782002040101e,0x18201c040101e,0x182002090101e]
set_option maxHeartbeats 0 in
lemma ZmW : Zd Zg ZfJ := capStep Zu (Zl 120 808 0 (Zb Zh 315 (unW 0x1b3c1df224d25b2520af555b262f2800001ff0d2df35b350e27c21bd93df7c521bb31df0e2527c52522af0e5262f2800001fff9f90f5e92df50e27c2ebc93df7c51e2520d5572d7f237fa37350e2222df241f57b6f5260f1e29b29b211f211f21b219f2800001ffec2df27c0e2d20001ff5e24c7df2729b252244f2262dfa4e2080df2e2a27257f1e9b23c20e323f2216f1e2a2260f0e270f27229b211f211f27d2b1f2800001ffdc2df0e2d2f1e2880df2e2a27229b28d2330e21b31ef1b31ef1e27229b36cdf22a510001fff9f32cdf5e2e0f9b9b25c5c0e327c3e2fc0001ff1e29b29b65f265f2335e29b29b11f211f2a900001ffbc2df2bf3e2a279b27292557292d10001ffa97951e241f57cc0001ff5260f1e27229be90001ff2242dfac2df3e27a0df32eb248f30d39b3362f3b7fe9f7335022df6a2df3 40))) (by decide +kernel)
def ZfK : List Zj := Zm Ze 512 9 [0x30500408051781e,0x30500408050d01e,0x305004082d0281e,0x1804088e0281e,0x30500412040281e,0x3050044e040281e,0x30503802040281e,0x3050ac02040281e,0x1a3c02040281e,0x30402802040281e,0x182802040281e,0x510182802040281e,0x190182802040281e,0x350182802040281e,0xf0182802040281e]
set_option maxHeartbeats 0 in
lemma ZmX : Zd Zg ZfK := capStep Zu (Zl 120 808 0 (Zb Zh 365 (unW 0xbb0df3b03b33b37cdf976535fc0fc87fafc0fc55c2df740001ff6ab0df60ab2df1e6a4fa4f7357f966360fc323f6016f69b0df3b0f6ffc3b0fca4fa4f7fc65fc60f903bb0f11ffc0fc4c2df9c141efc141ef8b0df9099fc7fc6936cdffc0fccc2df32cdfdc0dc3dfdf1bab09aa7690667fc0e0aa760dc0dc7dc60e0eb3b0dffc9009fa66d0d5aa7feb3e5fe9f7035eb2dfdc422df05d80f7c2df52f0dfab09aa7dc07690667fc0e0aa76090572c2df60e02b0df98d903b3b76740df690660001ff3b09c2df99091b0b0dfd31df5fc9596595f64f053f51c2df3a7df70f93df5dc1b636905c65c6763e0f60606da0df65c1df6569066a4f7a4f690665b56060518f60dc1041efabaa7696709dc07060b0aa760e090576b2df60e0ba0df032ffc0e032fa4f7a4f60e07c2df11f02bf009a0df00cc60f9093f00db2df762e08a0df00f1df0cccc5c3b0035f690ffc008b2df762e0 43))) (by decide +kernel)
def ZfL : List Zj := Zm Ze 512 9 [0x782802040281e,0x182802090281e,0x182014010201e,0x60102014040d030ea,0x60800810040d030ea,0x608008100410030ea,0x1020880a02030ea,0x625008100a02030ea,0x300810b802030ea,0x180408300137e,0x1020880a02030d2,0x3008100a02090d2,0x3008100a02108d2,0x3008100a02080d2,0x3008100a4b010d2]
set_option maxHeartbeats 0 in
lemma ZmY : Zd Zg ZfL := capStep Zu (Zl 120 808 0 (Zb Zh 280 (unW 0x1d6f70f441e164b074b871e18d117f8df30f13b764b416c30f94b876791f70117764b447730f74b810e4105c441e14d2df764b40e9c8144b20df060114400b53df0601144002e1575e411a784f5446c1157522d2dfb12df2110e411bf1bf6c20b1bf1bf426c1ad11f2146c8e6f6c3b842f14400b1bfe6f440ad0606c16c1008d46c1bf6c30f06f2126c1b7214e6f86ca33df781bfb0df4d1b31b380faa73530d5355a71b5bc2df522df5cc570d2df551bdb0df1b6c1df091b1b5b69066a4f5b04f0e042f3c2df060dc0f93dfdc00dc090f4b0df33b353557fc4d307faa735fc557e3f555b2df5 29))) (by decide +kernel)
def ZfM : List Zj := Zm Ze 512 9 [0x3008116205010d2,0x8104405010d2,0x698008103805010d2,0x3009140805010d2,0x3140040805010d2,0x78040805010d2,0x18200204010d2,0x3008100a020907a,0x3008100a020807a,0x3008100a490107a,0x3008100a1a0107a,0x30092808050107a,0x6890085808050107a,0x6080085808050107a,0xf0085808050107a]
set_option maxHeartbeats 0 in
lemma ZmZ : Zd Zg ZfM := capStep Zu (Zl 120 808 0 (Zb Zh 280 (unW 0x1b323b37bed7b32a0fcd3a1f53324f3951df01b6b70f2fd2dfcda1f01af851df04b56b1b24fa1f92f33b3b7b663f66b06e2df20096b98c94b8924f9263f60f2022026b4e0824f06f1df0a0feca0f41f6eb20050f066b05c06b9c004b824f03b663f03c8d2098ca0f3b7b66b201e94b8a0f63fa0f32f6a0f05c00eb20053f066b9c9c24f9c9c8442e10e45711443735110e4575239b211576e137351e1575211300f2195a5f4b4b405d6f00e6e2fe2f895fdf8df6b34f1164b1414107998763f33f44b592f632e14e40306110e43d2df06011440ab00cfdf0cfdf161e164b05f3e400754b87 29))) (by decide +kernel)
def ZfN : List Zj := Zm Ze 512 9 [0x30400408050107a,0x190180408050107a,0xf0180408050107a,0x780408050107a,0x30085812050107a,0x3040042c040107a,0x182002040107a,0x182802040287a,0x60102014042003132,0x1020880a0203132,0x1b008100a0203132,0x613008100a0203076,0x613008100a0209076,0x3008100a0209076,0x309804080501076]
set_option maxHeartbeats 0 in
lemma Zna : Zd Zg ZfN := capStep Zu (Zl 120 808 0 (Zb Zh 335 (unW 0x1bef0df3c21b95db2f5350df1b7c33f201b042f01be5fb0fa2fccd0f6f2df912df0b0b93f350df007d200de2df0350df09c9cd0f0e9c8df0df0bd1ffe2df0cbf2203f03fe6f0bcbd0f0c0e201a7df02f0e2f001100d0f02fd0f0111e0221a7df30e2f00d0f6d0f01100441e086f01a7df281d0f423b81c0dfab090d3b7b69063f6663f7b3b0e00d0d060dc024f0dc0dc0dc60e0220d27b3e9b63f9b21b2cd2df0d37b9b9b0e27c27c527c9b9b24f0e9bc51df3321b253f37bcd9b9b3a1f9b9b36f7e2df324f9b310001ff08c1df630907bcd7b300cd0a1fbb03096f0263f5563f7b220d27b2523b0d37b352a0f225200f50e224f300f234f27b263f63f6b2563f200e203b23b3b280e224f2b27b226b263f60f20211f03c23b03ba0f280e224f2b0e29b6b9b6b63f2270f7b09b9b01b0d2ad2df28281e224f9b 40))) (by decide +kernel)
def ZfO : List Zj := Zm Ze 512 9 [0x3008100a020907e,0x3008100a020807e,0x3008100a2f0107e,0x3008100a1a0107e,0x30089c08050107e,0x60a0700408050107e,0x31580408050107e,0x6080500408050107e,0xf0500408050107e,0x30400408050107e,0x190180408050107e,0x350180408050107e,0xf0180408050107e,0x780408050107e,0x30402802040107e]
set_option maxHeartbeats 0 in
lemma Znb : Zd Zg ZfO := capStep Zu (Zl 120 808 0 (Zb Zh 286 (unW 0x5c0df321b27d30d35350fe9f733e5f803dfd0fa35255722a272523b334f7352a0f2257d0f50e2300f234f272525200e203b23b0cfdf2822d0f2b280df227257f263202223f06623f2816fc6f6b27225260f20211f03b0a0f282d0f22b1e26d254c01ef2270f702501b4c01ef2cf2df28282d0f229b1b323b352a0f33b709df733d0fa353c0df01b6d23c70fb2f91f0a3b3b7669020703df000e98d0f9400001ffe31df803df53e7df92f8f7dfdc1e272e0f6006628df8df6b260f2022721e0d0f00801f1df0a0fa0f61f6eb200eb760e09cd0f00803b6050f8d203b769209d0f998a0fa0fb2f6001b200303df760d0f0e9c8 31))) (by decide +kernel)
def ZfP : List Zj := Zm Ze 512 9 [0x182002040107e,0x60800810041203056,0x60102014040d03056,0x60800810040d03056,0x60800810041003056,0x2601804080203056,0x3008100a0209056,0x304004080209056,0x3008100a0206856,0x304004080206856,0x3008100a0208056,0x304004080208056,0x608008100a4201056,0x304004084201056,0x18045c0501056]
set_option maxHeartbeats 0 in
lemma Znc : Zd Zg ZfP := capStep Zu (Zl 120 808 0 (Zb Zh 258 (unW 0x3e1556e41184f53d565f446c1152520e4f03df712df21b1b87f1f1f4a4d05f705f44f5560001ff30fd4f6c67f7c250f70f4a4c01ef4a87f67f2e18d0e14411f1f7d13df56c612df32f22e18d11f1f7c0f944116c19984144144f6f5c1e150f7e3f56cb03df33fa7ca02df210e4104f5c441e1eb762f51e46c4a03df33fa8ff1df8410e41e1ad7a13df56caf1dfa212e41e1340001ff7350df06c49c9c814141e6f0e46c16c10b20b20b26c10b11f28d46ce6f726c06f21e6f0bf726c1b7214e6f0bf786c4cbf781e6f726c70e2a272520d5505f723c2ef2df305f7350e27c27c57d0f5239b2 29))) (by decide +kernel)
def ZfQ : List Zj := Zm Ze 512 9 [0x608009d0080501056,0x60800858080501056,0x300858080501056,0x6081c004080501056,0x60805004080501056,0x305004080501056,0x7804080501056,0x1820022e01056,0x304004e80401056,0x3040042c0401056,0x3040e0020401056,0x304028020401056,0x1820020401056,0x7820020401056,0xc80c020401056]
set_option maxHeartbeats 0 in
lemma Znd : Zd Zg ZfQ := capStep Zu (Zl 120 808 0 (Zb Zh 309 (unW 0xe40e1440e1f60dfd40df440e19b5f9d40df0e46c11d2f2d2f29d2f25e1571e1a784f56c115752113df222df20e42e10e4571144a73d56c1157527c7c21b8c0df1b1f1f444fa84f84f5a07fe9f7a84f6c8a0001ff7cabf2423df50f022df561f6c16c2e563f63f55cc5423df6c728df72551bf51df3c84f1f1f480f84f7cd3d7b84fa1f53d6c3af7c230001ff2cc623dfe12dfd1f51545505f705fc6f5d0fd1f545f6c5ce4df5250e43e1551165f4484f53d56c115252013dfc12df211572e134f2e1a784f5116c1157520e100f00f21b019a05faf940afaf91f7006c080800dc006c0df44d84f490f70fc03df91f2422df6c563f55001ef729df1b084f1907cd7b93d40cd0a1f506c08081e0d51df4eb3d70f4313dfcda1f2454c01ef570f45d0fce4df5 37))) (by decide +kernel)
def ZfR : List Zj := Zm Ze 512 9 [0x1300c020401056,0x18200204014a6,0x18200204014aa,0x60102014040d03162,0x60800810040d03162,0x3008100a0210a6e,0x31400408050126e,0x182002040126e,0x18200204011ca,0x30400408024b01a,0x36010201404210901a,0x6130201404210901a,0x32030081004210901a,0x60102014040d0901a,0x60800810040d0901a]
set_option maxHeartbeats 0 in
lemma Zne : Zd Zg ZfR := capStep Zu (Zl 120 808 0 (Zb Zh 221 (unW 0x11af1df1419ca4f41eb4a4f33f0a4f11d23df100e1bd739b9d1d22df72440e116f110e45511441b57d56c110e452527c7c27e1551e135352e152c6f5239b2195a5f56105d6f0668be2fe2f895fc6f6b56591f501159651150c6f22f78b8169f24c6f22f0b21169f8c6f422f8b8442e10e45511443535110e4525237c2442e10e45711443735110e4575239b20e10e40e1f60dfb5f0e40e14db5f5df60df6c11ad2ad2213df322df2 21))) (by decide +kernel)
def ZfS : List Zj := Zm Ze 512 9 [0x6080081004100901a,0x1020880a020901a,0x60e008100a020901a,0x62b008100a020901a,0x625008100a020901a,0x1e0a008100a020901a,0x3008240a020901a,0x3008105a020901a,0x300810c2020901a,0x30081060020901a,0x300810b8020901a,0x6130081038020901a,0x1b0081038020901a,0xf0081038020901a,0x3040045c020901a]
set_option maxHeartbeats 0 in
lemma Znf : Zd Zg ZfS := capStep Zu (Zl 120 808 0 (Zb Zh 204 (unW 0x4114bc1e11d5bc9b9d4032df51f20e134f155f08f55f1365f9d13e4df39d31ef2e155f08f55f073dfa6f9d13e4df00001df1408f1b70f0111e41411f63df11f6c9d3b210e41e08f41e10c7359d408ff22df7211e41e10c7309d49c9c339df9c810e43e4df08f3e4df3e4df411b3f11f9d43e4df9c2bf9c81b9c1df8b8b49f68b05c00eb2b00963df04b01cf9c9d9c96f9c9c89c8ac0df183edf08f2da0f1b1486f185edf55f2d2d11b43101ef3101ef55f2d2d1932dff31df4740001ff61f70c0f9c92f10e415f0144c53df0601e19dc0f1e086f4141e22df 28))) (by decide +kernel)
def ZfT : List Zj := Zm Ze 512 9 [0x6080085808020901a,0x6080980408020901a,0x6080500408020901a,0x32000408020901a,0x30400408020901a,0x1b0400408020901a,0xf0400408020901a,0x33200408020901a,0x3008100a027401a,0x300810c2027401a,0x3008100a029581a,0x30400408025781a,0x6010201404206c01a,0x6010201404201081a,0x3008100a201081a]
set_option maxHeartbeats 0 in
lemma Zng : Zd Zg ZfT := capStep Zu (Zl 120 808 0 (Zb Zh 201 (unW 0x47f47fc60df15f15f47f91f15f3b86f147fc60df08f415f4447f6c30f247fa4ff3f3b14471b86ff3f3b14e32df140e5c311443739b45c35c72116f441e1463df766b846c9c9c810e4105c441e10c7309d422f9c9c89c810e4105c441e1cb766b88449d422f9c9c89c84145c139b9d466e10c7359d1432df724e1e73dfcbbccb9d11b0b2410e41e10c739b9d41b7241443101ef41e10c7359d132df72bc0df40c383df70fcf2dfc32df101df1e73df70f9e2df161df4838df973dfcdad2df 24))) (by decide +kernel)
def ZfU : List Zj := Zm Ze 512 9 [0x60102014fc021081a,0x1020880a021081a,0x1b008100a021081a,0x3098100a021081a,0x3128100a021081a,0x3008100a027181a,0x3008100a029601a,0x60102014040d3e01a,0x60800810040d3e01a,0x30400408023e01a,0x3008100a024b81a,0x32000408024b81a,0x3008100a026c81a,0x6010201404100681a,0x6080081004100681a]
set_option maxHeartbeats 0 in
lemma Znh : Zd Zg ZfU := capStep Zu (Zl 120 808 0 (Zb Zh 221 (unW 0x155f414137f050001ff155f411411b90e1bd30f1e1cb766b44119d30f1b1c8411e41e10c7359d1b7212e41e1cb766b1e49d1b1c80e1bd739b9d14bf721bf1df1149516f95f5511598766b406c30f51c8553c591f501159885766b4450559d22f51c8583b36bd85edf85edf385edf85edf730f85edf3b9fd6c30f3bcc60af0c30e91f77e8df91f30c01f0c0ae2df9d7e8df1bb00df47ff3f9bff3f47fc57dff3f011f3ff3f9bf02f11f3f022f29fe00df063391f3015f631139443030f3410df0de1df60ff3f8da4f0e17 26))) (by decide +kernel)
def ZfV : List Zj := Zm Ze 512 9 [0x3008100a100681a,0x30400408100681a,0x3008b80a020681a,0x601208100a020681a,0x6010b0100a020681a,0x613008100a020681a,0x60a008100a020681a,0x3008100a020681a,0x23008100a020681a,0xf008100a020681a,0x30081060020681a,0x30081038020681a,0x3040045c020681a,0x6080090408020681a,0x6080085808020681a]
set_option maxHeartbeats 0 in
lemma Zni : Zd Zg ZfV := capStep Zu (Zl 120 808 0 (Zb Zh 232 (unW 0x361df484cdfa73df9bcd2dfe12df581df45c5c673df1d9d2dfd40001ff40e155f441d1d1e11d51d9b9d422fb6f51f44f1b211e455f355f1365f9d43e4df3830001ff10e410c5c441e10c7359d422fb6f745fb30001ff21134f110c5c3e10b7351e19d22f9c0001ff700f202df2d80df3e1aaf5c110bf3f163df77f2e19d22f8af8bf5f830001ff210e410c5c441e1cb766b1e49d22facf1c8ff1df8cc0df4a4f32d77df2df952df0201df140c0b0c0cbe2df912df261df484cdf3b6b7bbd2df0481df45c5c163df1d38d2df050001ff110e411d1d55f441e1bc51d6b1e49d22f37f4bf5f1b23e141f1f5c8d114146c9d122f1b3e1f1f5c418d0e14146c9d22fcf1df 33))) (by decide +kernel)
def ZfW : List Zj := Zm Ze 512 9 [0x30089c08020681a,0x6080980408020681a,0x6080500408020681a,0x30400408020681a,0x230400408020681a,0xf0400408020681a,0x33e80408020681a,0x33200408020681a,0x190180408020681a,0x260180408020681a,0x6080500408050681a,0x30500408050681a,0x30402802040681a,0x3008100a027481a,0x30400408027481a]
set_option maxHeartbeats 0 in
lemma Znj : Zd Zg ZfW := capStep Zu (Zl 120 808 0 (Zb Zh 278 (unW 0x145c145c35c35c11443739b422f5c35c77c32145c165c65c45c116766b4422f5c65c1c8681b1d0dfebf1f430c31d5c0c7cfe9f70c39d42f22f003df0cd3f512df5ebec0dff1f0c5ca4feb340ca4f39cf91f7a4f60c22fff2df3e7df9ddc412df0fc0df41d470f91fc03df422df14414411143df5c110b11f9d4105df22fbbfa3f112df241414411043df5c44110b11f9d105df22f0afd2f1b241145c35c139b9d422f31b4414455f355f1365f9d43e4df3b30001ff3e10c5c1e10c7359d122f37f745fd02df2e80df6e149f5cb0ff3f673df2c19d122f37f0b45fb30001ff241441440c5c1e10c739b9d422f4bf77ca02df2dc0df430c483df7ef2dfb7f022df301df10cf73df0cce2df54f1441345c5c13446b9d22f3902df 36))) (by decide +kernel)
def ZfX : List Zj := Zm Ze 512 9 [0x50010201434020801a,0x80081034020801a,0x102014fc020801a,0x10201534020801a,0x1020148e020801a,0x1580100a020801a,0x60e008100a020801a,0x638008100a020801a,0x613008100a020801a,0x50008100a020801a,0x3008240a020801a,0x300810c2020801a,0x30081060020801a,0x3040045c020801a,0x6080094c08020801a]
set_option maxHeartbeats 0 in
lemma Znk : Zd Zg ZfX := capStep Zu (Zl 120 808 0 (Zb Zh 211 (unW 0xf71df18d52f11f0e18d1165f111f411f1f1f5c3f9b6c9d11b51f21e18d1108f30f1fd735416c130fe52df721e18d0e1fd739416c19781bbc1df5d60aaf8d2b0959f8ba63df5b4b9206c59f998b94b86e1bda6f116c9dc52df401df1186f191f55f2d1f63df9562df6c63f18d3b9a2fe63df1729df041df1643df8d797992ff41df1131e1cb01ef31cb01ef16cdf01ef60e17f8df7f8df1bda6f2e19d6c0be1df12c1e165f1853dfa6f2e1d0f9d6c0ee1df2e18dc47df8d8d18d8d1753df3e19d6c8d08d1e18d11a6f41bd4419d16cb52dfa5f130f8da6f6e2f 28))) (by decide +kernel)
def ZfY : List Zj := Zm Ze 512 9 [0x6080085808020801a,0x6080500408020801a,0x82200408020801a,0x310400408020801a,0x350400408020801a,0xf0400408020801a,0x10201434021001a,0x628008100a021001a,0x30400408021001a,0x30085808051001a,0x30400408022b01a,0x10201434021481a,0x1020148e021481a,0x30400408021481a,0xf0400408021481a]
set_option maxHeartbeats 0 in
lemma Znl : Zd Zg ZfY := capStep Zu (Zl 120 808 0 (Zb Zh 248 (unW 0xe18d0e1fd30f11fd7356c130f1b722e18d0e1fd30f1e141fd739b6c130f3c720e1bd30f18d11bda6f2e19d6c30f1b0e1bd30f18d11fba6f41e19d6c30f1b1e130f311413739b1172df3272561df3b3b86f1015f85f838df85f0de0001ff4838df3b3ba1f6b838df6c310001ff3b28b24f411486f11415f1af1e144283df739b6c47d80f2721a5f86fc60dfc60df02f657e2fc62df4f6edf1115f055f4a6f0e1653dfa6f4a6f0e19d6cad004e1fd7356c1262df72d1f2e1311eaf1357f9beaf6c19ffdf316f980df3e18d186f8dc47df8d136c1186f8d38d1e18d11a6f41441bd9d16c062df3d0df186fe9f103df662df461df1c47dfa1fcddd2df 32))) (by decide +kernel)
def ZfZ : List Zj := Zm Ze 512 9 [0x30500408051481a,0xf0500408051481a,0x30400408021e01a,0x182002041e01a,0x3008100a6d01019,0x3008100b2d0101a,0x3008100ae40101a,0x608008100a650101a,0xf008100a650101a,0x30400408650101a,0x3008100b2e0101a,0x608008100a420101a,0x30400408420101a,0x30400408ea0101a,0x3008240a780101a]
set_option maxHeartbeats 0 in
lemma Znm : Zd Zg ZfZ := capStep Zu (Zl 120 808 0 (Zb Zh 375 (unW 0xebf59f1df08b23f58b5e0f6006f2b00500cd65f4b08bd0f09d04b80896f03050df174d4f305f705f39b0b22f22f24f7c71310bf327860df152f47705f705f39b1b30f37c743467f37760df70f474c01ef471b8467f3b30fd8899fb1c66b400816c1bf1c897c40df152f47705f705f39b30f1b30f37c743467f37710b734f734f351730f30f38b713167f374b70f474c01ef476af08f8467f0b0b01b6c86c93b766b41c0816c1c890b0b0c31100cb1c66b889c9c0849c9d9c9c89c89cdb1919699f3db116a0001ff101cd01ab9ab03023f613cfcbab011ab9030f399f023f630f101099f0c6f60100ab00ea2dfab99f00e43e10e4c60df2c0e144eb15fe43df2c6c110e40b20b20b722df241141e144eb15fd40001ff2c1e144283df739b6c40b1b2d0001ff277c622df28d13330fbd8bfd709df73b36c30f3b58d132d91f330fbd8bfd2d91f791f66c30f3b0 42))) (by decide +kernel)
def Zga : List Zj := Zm Ze 512 9 [0x6080085808490101a,0x30400408490101a,0x1020880a4b0101a,0x62b008100a2f0101a,0x1e0a008100a2f0101a,0x60805004082f0101a,0x304004082f0101a,0x60e008100a1a0101a,0x25008100a1a0101a,0x1e0a008100a1a0101a,0x3008240a1a0101a,0x60800858081a0101a,0x60805004081a0101a,0x1e0a008100a470101a,0x10208962050101a]
set_option maxHeartbeats 0 in
lemma Znn : Zd Zg Zga := capStep Zu (Zl 120 808 0 (Zb Zh 186 (unW 0x60e1631e14e400341e7df410df038d0dfbd60f18bbd709df24b2df7d0df60f52f1cbe9f23b2df810001ff60f52f1cbcda1fc4fdf21bec1df260f2b022022e08b09d04b896f06d0dffb60f18bbd83edf26b0001ffa6f3b4bd13b1bd31bd39d6cc72df141df60f42102092f9141ef9141ef8b0b6bc05f11cbcb0c70f405f39b005f749d413df5001ef72b72df5d0dfae31ef0583df70f91f1d0001ff1b2df4d0df3f1df32d709dfa0f0b2df2f1df3b2d2d0c10001ffd6f170f44601e12e09141ef9141ef8b0b6bcbc11cbcb1d73409b49d313dfd0f72a72df661df9141ef0b73dfcda1ffd2df 29))) (by decide +kernel)
def Zgb : List Zj := Zm Ze 512 9 [0x3008125e050101a,0x81044050101a,0x280081044050101a,0x6280081044050101a,0x811b4050101a,0x60e0081038050101a,0x6380081038050101a,0x6980081038050101a,0x6130081038050101a,0x30082438050101a,0x6010b0a808050101a,0x608008a808050101a,0x3008a808050101a,0x6080090408050101a,0x30090408050101a]
set_option maxHeartbeats 0 in
lemma Zno : Zd Zg Zgb := capStep Zu (Zl 120 808 0 (Zb Zh 251 (unW 0x1b631967cd3340cd66b5c5c45c5c61c868622f6681df41d1d70f4cbcd5ca1f613df23c981df1d11f6f9cb7cd1d641d4473df1d41d403cd1d6b45c5c1d31c84d0001ff8460df9d22f43fb81df11d470f4cbcda1f513df2f50001ffa81df3b6b37ba1f0e2df01d1df620d53df2005b4b4b265f0e04b04b80804b0501df1c53df40c0c4070f491f07bf7b2df63f1b44b7492f86c63fa53df47744729df8241df56f4772092f8339e11e32e10b2321e13f72df219a5f19e2fa5f36193403d6f00e6e2fe2f095fd0f6632e14e403061144410df06011440ab00b3110b9fb466b0fd400716c1c83b 29))) (by decide +kernel)
def Zgc : List Zj := Zm Ze 512 9 [0xf0092808050101a,0x300b9808050101a,0x6080094c08050101a,0xf0094c08050101a,0x300cc008050101a,0x300bac08050101a,0xf00bac08050101a,0x300bb008050101a,0xf00bb008050101a,0x6130085808050101a,0x6630085808050101a,0x6500085808050101a,0x1b0085808050101a,0x750085808050101a,0xcc408050101a]
set_option maxHeartbeats 0 in
lemma Znp : Zd Zg Zgc := capStep Zu (Zl 120 808 0 (Zb Zh 305 (unW 0xe163114e403110644e50df01160440ab03bf61df03b13b09bfcd02fb73df10cd3b0a1f02f004e2df0e024f03be61df03b13b0f3fcd02f973df10cd3b0c45df02f0c47df03e2df0e024f0c61df7bfb1bd6b60f9bc4fdfa1f2890dfb61df3b01d1d6bbc9b3a1f02e2dfd10001ffa61df3b00c0c6bbc9b30838df01e2df1b313b373b3318bcd37b30f30f130f30f37e2fe2f28b30f35d631967cd3340cd66b30f30f130f30f61ce2fe2f88b30f63b73312cbd18bcd33b3130f6c7230f3b3b113b9fb73612cbd40cd33b6b130f6c1c830f3b80f631967e39df3340a501ef6b461c88b6db31efdb31ef13b373b3318ba301ef7b13728b3181df43af8c70f4cba501ef713df381df3b3b113b93b785f85f640773df4006b46c1c8d0f3b3b76310bd18b0316c723b 37))) (by decide +kernel)
def Zgd : List Zj := Zm Ze 512 9 [0x32e804080501019,0x31e804080501019,0x6370700408050101a,0x62030700408050101a,0x32030700408050101a,0xc4030700408050101a,0x6e21c00408050101a,0x6136800408050101a,0x35500408050101a,0x36d80408050101a,0x60a0980408050101a,0x6080980408050101a,0x6930980408050101a,0x30980408050101a,0x1b0980408050101a]
set_option maxHeartbeats 0 in
lemma Znq : Zd Zg Zgd := capStep Zu (Zl 120 808 0 (Zb Zh 289 (unW 0xbada01df111e0bbc02f01f0b133f101d0001ff0bc01d30001ffdf0001ffe00df4d7e0001ff08b9d882dfad901df110b90b66b01f0b40c400c03740c31c86e0001ff8b00df9d782df300001fff01df2cbcbc335c58f2f2dfe01df1bccb70f813df2d40001ffd01df2d370c91fbc0001ff07cf110b90b966b01ffb4bd40bd071bd1c88b9d682df1bf11df110b90bcb166b0b40c400c37491c81e7df9d582df801df0b52f0c96c63f63f7580729dfdca70df1b528292f541df451760f8b2292fa80df1b17728d8092f341df5528292fdb13db1db131db3a2f3aaf33db0e1cb3f0f48f11310b1443dfdb33ab1e310b1db0b31e7df0b332c10b39d0001ffa22df13db1db131db3ac3ac3ac3db0e1cb34c0001ffac11310b1343dfdbab33faf1e310b1db0b31e7df0b3d0f30d10b3282df770df 39))) (by decide +kernel)
def Zge : List Zj := Zm Ze 512 9 [0xf0980408050101a,0x320980408050101a,0x39900408050101a,0x351580408050101a,0xf1580408050101a,0x32a80408050101a,0x36e80408050101a,0x31280408050101a,0x311280408050101a,0x351280408050101a,0xf1280408050101a,0x31f80408050101a,0x36f00408050101a,0x6500500408050101a,0x1b0500408050101a]
set_option maxHeartbeats 0 in
lemma Znr : Zd Zg Zge := capStep Zu (Zl 120 808 0 (Zb Zh 335 (unW 0x2ddd0df012d2dfaf002f10ff0001ffc57dff3f0e00af00fb2df00bd0df7fb1cb60f7bdc5fdf2db2dfee0df619366b403730f30f130f30f661ce2fe2f8cb2df6670dffe0df3b112d92d2d66bebf40283df2d742d491f15f3b3b6c1c83b8bb2df3bc22df335bd18bfd3713b6c723b580df2e357f3b6b3853df13eaf313eaf6c16f9ffdf3b80df3e3753df138d8d18d8d3c47df86f6c38d38d112d92d9366bfb40fd3713b6c1c83b0f0df61936166b40323f7130f61c8ab2df6e60df1f0df3b112d92d2d42d66b040183df07415f3b6c1c89b2df3bb22df2d34f34f1635018bfd07134f6c723b110001ff66357f96b301323f0123f6c16fc6f6bf0001ff619366b6403d6f75c5c45c5c661c86895f5c65c870df0badc01df2c77f46f0b133f18b2d0001ff8b2c0b2d1d30001ffdf0001ff0b8b3c7e0001ff28b9da82dfadb01df110b0b350c0b10c18b0c8b30b710c3700f7e0001ff28b9d982df 44))) (by decide +kernel)
def Zgf : List Zj := Zm Ze 512 9 [0x540500408050101a,0x33180408050101a,0x5700408050101a,0x6e00408050101a,0x1b1400408050101a,0x34980408050101a,0x39980408050101a,0x39a00408050101a,0x39a80408050101a,0x30403808050101a,0x3050e008050101a,0x300824f2050101a,0x3009e812050101a,0x30500412050101a,0x30400412050101a]
set_option maxHeartbeats 0 in
lemma Zns : Zd Zg Zgf := capStep Zu (Zl 120 808 0 (Zb Zh 369 (unW 0xad3d1df2b0e2bbf252270f5b0250c0f7b2b23df4b8287b227c2296f22e0df0eb6097b04bfaf007b0991f5b006004b8087b0e0dc0050f622b225b2e0f6064b5c5c4b64b4b8282296f22d1df5557f2b655b5209cd4b96c594b8996f9910001ff096c808063f90a91f5005c01ef080a7dc001b741df282895f1e270f5025b0f2a23df92f282a722cc61933403030f30f161ce2fe2f8d0f6113b93b9361fb40bd3013b6c1c83b5d6193619340323f0123f1c8c6f6390df6193a5f36403d6f05c5c461c86895fd0f62c10e2ca5f02f02f109bfd6f09bf9bfe00dfe2fe2f095fd0f1b11336e11e31e1160df232113c82df22e1634e41103064411f50df060440ab01b990df110b90b64bc4ca8dfbc01f0b41d401d03041d31c83cf88bd0f9db82df2ded0df012d2dfaf001f10583df91ff3f0e00af000c2df00 39))) (by decide +kernel)
def Zgg : List Zj := Zm Ze 512 9 [0x33d80412050101a,0x310180412050101a,0x190180412050101a,0x940180412050101a,0xf0180412050101a,0x780412050101a,0x400408220101a,0x309804081c0101a,0x30400532040101a,0x6080085854040101a,0x30400454040101a,0x30400482040101a,0x6080085894040101a,0x30400494040101a,0x304004a6040101a]
set_option maxHeartbeats 0 in
lemma Znt : Zd Zg Zgg := capStep Zu (Zl 120 808 0 (Zb Zh 356 (unW 0x281df33152f45d0001ff3752fc3f39b13d13df723352fbd452fbd73f1f3139b16cf1f72d92df471df3cda1f6e2df881df33152f41d37cd1d339b5c5c45c5c3c13df77c32322f3ebd81dfeb1d118d0001ff52f1d7cd31d1d341d431d9b45c5c1d9d0af77cb7f2460df22fc92df560001ffe81df3c73df9ba1f53fd30001ffae31efae31ef3152f4bc37a39dfbc39b43a13df72331b411dfaf0001ff365f5e355f43dd0001ff0b9d330e433442e10e41e3110e4d50df232113a92df2f0f6d1df2b57b5b2b27b28b28b2bd43df7b7b5b7b7b28b2b27b8b28b00f2200f296f8b00f2f0f5d1df34f2b5b2b52b52b02b220ad2b543df7b4b82b28b2296f2bc70df2b1b62b5b2b57f2b632b02b223f04b2b4b6623f4b82b816f8bc6f2296f2bc0f4d1df2b5b2b2b52b60f2b028b01b2bf30001ff0a83df8b4b82b86c8b2d2f2296f2bc80df0dd1df605b2b04b0e028d2b004b8088b0096f0690df6bd1df62b97ba5f5b6207b04b664b8687bd0f6596f6 46))) (by decide +kernel)
def Zgh : List Zj := Zm Ze 512 9 [0x608220042c040101a,0x3203040042c040101a,0x4c03040042c040101a,0x3098044e040101a,0x19018e002040101a,0x6080504c02040101a,0x30404c02040101a,0x190184c02040101a,0x608050ac02040101a,0x3040ac02040101a,0x30409402040101a,0x6082202802040101a,0x32030402802040101a,0x4c030402802040101a,0x5702002040101a]
set_option maxHeartbeats 0 in
lemma Znu : Zd Zg Zgh := capStep Zu (Zl 120 808 0 (Zb Zh 245 (unW 0x442e10e433110e41e3110e4470df23233a2df2ae0df60f437f10b51f11fd3f06fe9fad4d0001ff2ec2df9e0df760f41c0001ff10b70f11f3f0001ff91f92dc2df6e0df60f52f152fe9f28a0001ffbd11fd52f4bdfd52f3f1f39bfd3f1f71fd6cf1f72170df1b52f452ffdfd13f1f39bfd3f1f71fd6cf1f72d60df1a2df5e0df3e9feb0001ff9c2df3c911df0e0b90e0b30b11f46f30b458f9d105dfd2f4cf28b0a2df3c811df0b11fd0001ff52f0c31d39b0c3740c9d8a0001ff77c4cf20bf92dfa40001ffa11df3683df0ce9ff0fbbf710001ff0b0b6c90e0b90b63f63f11fd40df0b133df976c4d2f4729dfd2f20bd2f1b611df2c3e36b34338f2df0b9d3971df60f43c16a0001ff9b11fccfa1fc0fe13df2871df7b60f70f43c1f9fcd11fb43dfa1f92571df60f52f152fcdc4fdfa1f2 39))) (by decide +kernel)
def Zgi : List Zj := Zm Ze 512 9 [0xd82002040101a,0x1182002040101a,0x18201c040101a,0x182002090101a,0x182802090281a,0x30700412040280a,0x183802090280a]
set_option maxHeartbeats 0 in
lemma Znv : Zd Zg Zgi := capStep Zu (Zl 120 808 0 (Zb Zh 228 (unW 0x1bc41df1b7e1dfcc5eb50f1b5b355bb5541f5b90fa2f90f36f51beb7d90f5b35317f33f3bb5b1f31b5b353b83dfb41df56e1df0e56b56b92f7535518f56b39edf5a9edf5b5f0f5193df3554b0e5351bce0df1b4e1df097b7b5b69066a4f5ba83df0e07b7b0607b096f0dc07b7b06dc00dc01b2e1df227b25b2522c0001ff57b5b253f2933df7b7b5b7b7b0e27c27b7b27b7c296f7b7c21b941df0e2527c525251f0e52c7f2733dfa551f57277c277c2a7277c2f80df9e19bff3f2e1c0ff3fa73df2c3e10b20b20b5a2df29e19bff3f1e1c0ff3f973dfbc2e10b20b20b4a2df2 28))) (by decide +kernel)
set_option maxRecDepth 16384 in
def Zvf : List Zj := (((((Zic ++ Zid) ++ (Zie ++ (Zif ++ Zig))) ++ ((Zih ++ (Zii ++ Zij)) ++ (Zik ++ (Zil ++ ZfB)))) ++ (((ZfC ++ ZfD) ++ (ZfE ++ (ZfF ++ ZfG))) ++ ((ZfH ++ (ZfI ++ ZfJ)) ++ (ZfK ++ (ZfL ++ ZfM))))) ++ ((((ZfN ++ ZfO) ++ (ZfP ++ (ZfQ ++ ZfR))) ++ ((ZfS ++ (ZfT ++ ZfU)) ++ (ZfV ++ (ZfW ++ ZfX)))) ++ (((ZfY ++ ZfZ) ++ (Zga ++ (Zgb ++ Zgc))) ++ ((Zgd ++ (Zge ++ Zgf)) ++ (Zgg ++ (Zgh ++ Zgi))))))
set_option maxRecDepth 16384 in
lemma Zaa : Zd Zg Zvf := (Za (Za (Za (Za (Za ZoI ZoJ) (Za ZoK (Za ZoL ZoM))) (Za (Za ZoN (Za ZoO ZoP)) (Za ZoQ (Za ZoR ZmO)))) (Za (Za (Za ZmP ZmQ) (Za ZmR (Za ZmS ZmT))) (Za (Za ZmU (Za ZmV ZmW)) (Za ZmX (Za ZmY ZmZ))))) (Za (Za (Za (Za Zna Znb) (Za Znc (Za Znd Zne))) (Za (Za Znf (Za Zng Znh)) (Za Zni (Za Znj Znk)))) (Za (Za (Za Znl Znm) (Za Znn (Za Zno Znp))) (Za (Za Znq (Za Znr Zns)) (Za Znt (Za Znu Znv))))))
def Zgj : List Zj := Zm Ze 512 10 [0x3008100a02030f9,0x3008100a02030e5,0x60a008100a0203031,0x3008100a0203031,0x6010b0100a020305d,0x3008100a020305d,0x6010201404120301e,0x6010201404100301e,0x6010201434020301e,0x601020700a020301e,0x60a008100a020301e,0x608008100a020301e,0x6203008100a020301e,0x3203008100a020301e,0x1e03008100a020301e]
set_option maxHeartbeats 0 in
lemma Znw : Zd Zg Zgj := capStep Zaa (Zl 120 652 0 (Zb Zh 787 (unW 0x427df2726b25200e204d20e0dfa1c2b1c828a2b700f22a2a0e25bfa711282811200f22a73e2dfed221227226b2f2f202b4f01b2b2f0ae0df0b1c2b1c828864df2b10f20b20b22d2f225bf0b2442828112288f21e2df82f224d2f22c70df007206b0e02e0f2001c01c8082b00b060e05abdf001088f00e2df600101e24b26b22c5f7029b01ba2dd0df221c21c828a2a9ba277c225bfa71244282841fa27ed2df3d29b4427c22580df009a06b00a0914f700500901c01c80820f060e020f079020f7dd2df61e0206e0df20074b6b273f0e04b04b04b4b1c4b1c8084b05bf4b4b1080f7e3f4b04b402f2f2022726b1e0200b00b0504df021f01c01c8085bf001061f0f82df72f001400110808cc8c0a2fe0f2098c0b8e0df78c6b20864df910f98c98c98c95bf991c91c898db19980f9262df8c99191c91c8980b0b04fec0b026f00eb2007e0df7ec6bec9cec9cec9c504df021f9c5abdf09c1c09c89c819c80f9cccec9c9c412df49c9c1c09c89c81b1bacbb4bbbbb4b90fe5fad90facbb31f4bab36fe3fabacbbbb4babeb4bbb4bbbbb0e4bbb4b04fbbebabd1fabc0fbbad93fab4bbb4bbbeb3b9ab093f9ab0ac3bb4bbbbb4b3b0b0f4d0ab03c0bb31f4b09ab03c8f7431efbb4b004b04b04b4be3fabbb0bb0e4b028f4bab09030abbb0ab04b4bbb4b01b1ba1b6dac6dc0f35fad50fa50f6dab17fabab1fab6dab1b20f3c20fa20f6d20f1b20feb1beb07f50fabeb1b6dc7f98faba62f20fabab05d990f3b969ab06d6633b0ab035f090ff0f060093ab06009020f01bab3c020f061e03cab50f090ab3600ab0a0ab00db1db1dbcc2cdb11eb10b10b11bdbab1bab2c10b1db0b1b0b2c10b0b1bc70dfdb13b2dfdb1db11db10edb1db1db14bbbbb4bdb11eb10b1c3fdf4b1ccdbebacbbc3fdf4b10b1bb4bbbb8f4b4b1bb4b870dfbb12afdb1bb1db1a72dfdb14b1 85))) (by decide +kernel)
def Zgk : List Zj := Zm Ze 512 10 [0xf008100a020301e,0x30400408020301e,0x30500408050301e,0x3008100a020901e,0x3008100a021081e,0x3008100a020801e,0x3008100a4b0101e,0x3008100a1a0101e,0x3008105a050101e,0x30081038050101e,0x30082408050101e,0x30085808050101e,0x30089c08050101e,0x30091408050101e,0x30700408050101e]
set_option maxHeartbeats 0 in
lemma Znx : Zd Zg Zgk := capStep Zaa (Zl 120 652 0 (Zb Zh 808 (unW 0x1b9a0df4cb0f93f5ebb0fb2f536f5e3f56b56bf5537f140001ffd3f7cf010001ff553f06ff5fad532f54bff01df4d3afab830001ff1c53afec0001ffd30001ff562f5bc0001ff1f0df88787df0e81b203df2e8427df4caa39570d56b74c9aa76a0001ffabcfaa73599a97d91dfaab9a7959020001ff995d57f50001ff987eb0001ff596af93c234c2dcf2560001ff2a3bb6bbb6b226f0001ff23c04df6bbb6b2e01dfa91df63ab226f26f7d6bb6b20cf01f225d2e50001ff282171dfbb6b22fa0dfab4d3b9ab0340001ff9ab0a3bb31f6bbbbb6b3b0b7ff9f0ab0850001ff0bb31f6b09ab03c8f6bbb6b0090850001ff0071dfbb6b001b300001ff1b3c54c6850001ff517f6a54dbbbb6bb6fbbbb6b7bf320001ff1c0001ff97f537f6d20001ff54e0001ffbbbb6b6d01dff9f65bbbb1cbb071dfbbbb6b6fe0df88203df88b86df3e84d2924b64bab0cca30001ffab2ab0a3ab06b4b20081df20273f4b09ab0304b49fab0205d0ad64b00eb2cc26b3c6b4c2e40001ff054f2a0d7f26b6b2d20001ff02f0001ff202b4f6b0c01df791df0c0f06bab01c00f40001ff04e8784df0e8eb2929cc72ff2f4c80f21af2020d4f2a01c0001ff26b00b01df9691df054f072f00ab0bcf02080f050fd1f032f00b1f080aa73538f570b0c5fa530001ffa302e0001ff4c0ea70d56b70a01dfa0705006f0001ffaab0a70b05736f50e0e90001ff0871b4c9eb4c97d8c4c75f97d7d80f32f8ce0f4cab9d4f9a3f98c8c91bf00001ffd4f3ba962f3b6b90d0001ff3bfbf93c99d1f990f1b990f91c989aa7350d573c1baa735344f14faab3353100001fff6f4c0ea70d56b74bf58f0ea75d5cc574d5562f51c5877d0b80f0beca2fec1b0b0add1f0f0f01f001b36fe3f036f026fec210001ffab05f0001ff4cc0f0bf00001ff0ae0001ffd20001ffa04d0001ff01f6b00b9cd1f9c90f32f9c1f0001ff09c1c089c1bc10001ff09aa76d90557ae0df0e0aa76d020f7dc05bf20f1c7dc020f7dc720f7dc020f7dc0dc0dc77103df6ddcdc0e022a2729b23d9b572eb2fd0dfaa73d9ba77c2a77c2a77c7a79b9b5bfa77127c2427c2cca7c577003df3d7c59b9b255722a272525e0dfaa7ed520ba700f2a700f7a700f2a700f25bfa771200f2a5774e2dfed00f500f21200f2 104))) (by decide +kernel)
def Zgl : List Zj := Zm Ze 512 10 [0x30500408050101e,0x30400408050101e,0x31400408050101e,0x510180408050101e,0x310180408050101e,0x190180408050101e,0x350180408050101e,0xf0180408050101e,0x780408050101e,0x180412050101e,0x182002040101e,0x182802040281e,0x601020140410030ea,0x601020700a02030ea,0x60a008100a02030ea]
set_option maxHeartbeats 0 in
lemma Zny : Zd Zg Zgl := capStep Zaa (Zl 120 652 0 (Zb Zh 688 (unW 0xb80df019a04b940a14f700d8f1c808020f504df07dc0010f910f0ab00808ad2dfa0760e014aa1df144744b4473f40d8f04b4848784df44010f110f1a92df70e4b00b0b905de0f10cc78c4bca1df490d8fd8f10f90b504df199d8fd8f1c810f110f9d9f98c9d5f9d5f9c72df998981b980dfabb2f1b1ba1b6dab6d0d6df0f1bab64f90f4dad1f6d50fdc93fdc62febdc7ddcc0f75feb1ba4d9bc0f04f9b0d9b7f0001ffc00001ffa81df901df0a0001ff3ca32f9b3c7c981dfbd0df7c53f35f7ca3f281df9b1b9c0df1bb0fb2f62fb2fb0f75ffc0001ff610001ff89f29f030001ff29f720001ff3e0001ff511df37fee0001ff610001ff2f0001ff49f4bf7f0df88303df2e84ced0da4cf10001ffa9f54fa37fed4cd11df4c0001ff54fa42fed4bfb10001ff4c00fe50001ff00f48f42f00fad00f427df4caa4c2b6bed4c2beded0da4c2bad24c2b910001ff24f0001ff2a20bab2b90f4c4c2b411df4cacf3ba3bed20b4c2b824c2b00f2aaf248f341df0e2870df4c4c2ba34c2b3e8bdfbb6b6bbbbb6b4c2b020001ff24c2b24f0001ff23bbc3fdf6bab2b1b4cad62b311df4cacf63bbc3fdf6b20b4c2b822b79f2e50001ff2b1fbb6b224c2ba4c4c2b4c4c2b6b82f4c2b82f9cf82ff2f4ca10001ff25f0001ff20b2b4f0bab2b1b4c811df4c4c2b4c1a1df3bb0f3b82f22cf0b4c2b824c2b2e50001ff27af241df22d2f2d70dfabab0a34c2b9ab06b62b963ab06cf04c2b07af2020e0f4cab9ab0306002b0e50001ff0a3f60e09131ef9131ef4c2ba94c2b94c2b6b92b7cbdf948f77f4c2b6cf24c2b2af0001ff20b20bab2b1c92b211df90a1df9c10001ff977f20b78bdf6e8d8f84c60d50d0d5bb6bc07dfbb6b6b0c0001ffe30001ff8d0001ff60d50d0d38f5bb6b67bfab60d60d60d5bb6b6e00001ff5d597f625f25f856bf550c0001ffbb6b88f54c261f241f2a29bb9f2bb130001ff6b9b0d9b2e0001ff2f0f2c5fad10001ffa4f0001ff29b9b290fab21b701df9cf54fa1af9b081df2ade00001ff22561df28ad0df82f5ff50001ff2b6f340001ff9be71df27c2880dfabab061f9cb0001ff3b969ab06b6633b0ab0e10001ff0ccf3af060ab0a7f914faab3ab06d6ab0a20001ff090f50001ff0471df60e0 102))) (by decide +kernel)
def Zgm : List Zj := Zm Ze 512 10 [0x608008100a02030ea,0xf008100a02030ea,0x3040040802030ea,0x19018040802030ea,0x601020700a02030d2,0x3008103805010d2,0x18040805010d2,0x30085808050107a,0x180408050107a,0x60102014041203132,0x60102014041003132,0x60102014340203132,0x601020700a0203132,0x6203008100a0203132,0x3203008100a0203132]
set_option maxHeartbeats 0 in
lemma Znz : Zd Zg Zgm := capStep Zaa (Zl 120 652 0 (Zb Zh 636 (unW 0x27224b2f2f202b4f0ac1df00b1c82810f507df0b225fd2f0e2442828112283f82f83f244223b2e70df007204b0e02e0f201c808507df3025f00110808110083f683f0111e070bc1df20774b4b773f00507df4b4b25f1c80800117783f4b83f4b4478784477072f2f2022724b0e0507df0b025f21f01c80110083f72f83f0140011080800fd30fde0f20fd734b2010f507df8c925f991c8db19983f8c83f9d9f11e9082df998980b0b0c300daf2000c734b507dfec9c25f21f0e9c89c80b19c9c83fec83f9ca10001ff49c9c09cb72df09c89c81b1b0dbb6bbb014df6b7d75f7dad0dbb6bab97fc7fab0dbb6babab1df6e828f0e80b0dfab3c3b9ab032f9ab00d3bb31f6bbbbb6b3b0ad4d0ab061f0bb31f6b09ab03c8f6bbb6b0090a2f053fbb6b0028f0bb0eb1cc14b5d4b41ad41b44b11bab1bab4b441f8e82e164b441b11e45d0e44b4e473f4110304b4ab411ad064b440ab014ea1df144744b473f40114b04b4b2e44b011920001ff74b4b444b4b0b40b0b1940b0b1982f82f40b0b199b5f982fd8fd8f1c42d8fd8f10f128bd2f20b8b28bd2f210f1d2f22f2dfd2f2d2fb4f29d2f20b41a171543d55711b48a1dfa73d5d8f121c47c277c7a7277c210f110f17c2a5773d59b21b7c7c215570b11a1718b10ba7ed518b100f2700f7a72504df171700f210f110f100f2a577ed500f2e72df00f00f241144b44b41c5f744547a1df4cbd8f48482a798df44210f110f1a73d9bd72df2 67))) (by decide +kernel)
def Zgn : List Zj := Zm Ze 512 10 [0x60a008100a020307e,0x30500408050107e,0x180408050107e,0x608008100a0203056,0x304004080203056,0x304004080501056,0x1804080501056,0x1820020401056,0x601020700a0203162,0x60a008100a0203162,0x608008100a0203162,0xf008100a0203162,0x304004080203162,0x180408050126e,0xf008100a02034da]
set_option maxHeartbeats 0 in
lemma ZnA : Zd Zg Zgn := capStep Zaa (Zl 120 652 0 (Zb Zh 635 (unW 0x79f155711a1718b1dba7ed518b864df171a0e725f2100f2700f2a8b7783f0b83f8b00f21100f20b8b00f2db1db1dbcc2c11eb10b10b1dbab1bab2c10b1e8b8f4e811a1779f1513d557152f1202dfa73d5864df17117c20e7277c2417c2a577b8f3db8f59b2382df7c7c279f155711a1718b1dba7ed518b1c120e7212700f2a8b77d5fdf0bb8f8b00f21100f20b8b00f20e179f14b14b11c5f71151102df10b864df0e1818122441818a7b8f0bb8f9b4417c120b2e80df019a79f04b10a14f700864df971c808dc000b00808a7b8f6b8f2e0179f1fb0e1714b173f10864df0e181800b7b8f4bb8f4b4418184100eb417d1a13d4f0f3d84fa1eb464febacc3d10f17ceb7cc0f7cde1dfbd0df7cb2f1a13d84faeb41e3f4a43d193f3caf0f3d4b2f10f9e844142e1447d43d484fa4414c5fa1e43d4114475f43cab0f3d4475f410f113c23c2447c4ce1dfad0df21b41a171543d55711b43e1dfa73d5117c2504df474a77c7a77c2a77c210f110f17c2a5773d59b2282df7c7c241143d4541c5f744541b41e1df110e4a2a20e47c42a210f110f1a73d9b0e47c4243f21b1ba1b6d0d6dad04f7d50fa3c6dab1babaab6dab1d1df1e883f4e8d80dfabab05d97d3b969ab06d6633b0ab004f0adeb0600914faab3ab0600907af083f61e0f91dfabdc044f009a0500a14f7009020f0720f061e0dc009020f783f683f1e0dc00 64))) (by decide +kernel)
def Zgo : List Zj := Zm Ze 512 10 [0x3008100a024b01a,0x6010201404210901a,0x6010201404100901a,0x601020700a020901a,0x6010b0100a020901a,0x601228100a020901a,0x613008100a020901a,0x60a008100a020901a,0x608008100a020901a,0x628008100a020901a,0x1b008100a020901a,0xf008100a020901a,0x30081038020901a,0x30089c08020901a,0x30400408020901a]
set_option maxHeartbeats 0 in
lemma ZnB : Zd Zg Zgo := capStep Zaa (Zl 120 652 0 (Zb Zh 667 (unW 0xb41cc10c1bc90f453fbc1d0c11bab417feb0cc12dfbcdf2df1a7f1702dfcb4f2dfd12df7cb7e2dfbc9bcb10b21f47d1e1df0b0c0bbc0b7bfdd0df70b7ccb2c130b41322df431ec6312c63ab40e6bc1cb1f2dfbc366bcb1ecec321f4ec6ec69f0dfececcb1b1919630b4ab1ab43ab461604df9758df030604df6912df106e2df93f0673f0100b06021f4ab0744df0ab0e010b2c0c0b11d3f18b2c18b10b0bb2f0c2c46f1a12df1db10b10b8b1c2df0b78b2c0b0b8b18b8b0b8b0b21f18b8b6f0df0b78b00f8b0b0b10b102fbc02f0b11f5f10bc1010b064f002f1912df10c2dfcbcb0bccbcb0108b08b021f1005f0df002f0cb012c2cc07dfecec2c322df6401d38f6026f26f1d1dbc6cc2cbcbc5d2df6bccb501d38f738f66b1cf25f25f9c6bf83f21f4f0df4b54114ec4ec4182fdfcb44cb4b02df758df441e1db2df7bc9b46e1df49c4cb4e0001ff72f80df015d04f0ec3bab040e12df677fdf607df0c00758df00b1f2d00cb2df76001d1df09c21f7d0001ff00701b5a0df0b10e0bbcec01f0b3c33f40a3f0bc0eb35fcb812df0c2df0b1ecb0bccb1cf1bec1df9c8b21f2f0df03fcb427df10b2cec0b0cf12df0c40377fdf77fdf00c19db10b90c7ab2df0c0b77035547df1cf9c21f9cf791b0df02c12c00c31fec3bc12dfab040631f2c0c97dfec0e03c3b00ca2df0631f6b31f00cf09c021f28f04b014e02df1440c4ec41404011015f001f1e1c92df764b4fa1df49c400cf0df004b00e0b080f2c75fdf10f1f2c604df19d1f0c2cecdaf43b0db10b9062df0b2c0bdbdb0bcb9010f21f1bde0df0b1cf9c59f90c1d04f0c3f1f607df0c026f15f30b10c0c1dec68f40c05a0001ff47fc9fbd5a0001ff0c840001ff7356b0001ff0cb02df77021f5ebdfce0df1cf9c750b1919bc01ffb11702df1010190bd001f10bb2dfcb70bccb6b0108b08b021f1003f0001ff01c080 86))) (by decide +kernel)
def Zgp : List Zj := Zm Ze 512 10 [0x190180408020901a,0x30081038050901a,0x3008100a025781a,0x6010201404101081a,0x6010201434021081a,0x601020700a021081a,0x6203008100a021081a,0x3203008100a021081a,0x3050100a021081a,0x608008100a020681a,0x3008100a020681a,0x30400408020681a,0x6010201496020801a,0x10201434020801a,0x601021700a020801a]
set_option maxHeartbeats 0 in
lemma ZnC : Zd Zg Zgp := capStep Zaa (Zl 120 652 0 (Zb Zh 682 (unW 0xe1fb0e1fd18cfb0e1b4fe0f0e1db3b3bfb3bfbfb1910f1993b0b2cc2cb2f10104d10050001ff100bd02c10e0f1ab10b2ffb9fb9bcbdf4fb10592df1fb100b00b021f1010f100b01df0900b338f0c5ffd1db10b92c0be0f10b58dfb58df90bfd73540492df0b3b77910f59f9a01df704d415d10c11dc0f4f0f1d1d0c1eb07f4d1f4c0f3c0c842df26f1def2df1f5f11b332df4f2dfa42df70cae2df0af9b1d1f5f21f47d3e1df0e0c1d5ebdf0cb9f4d70ceb3c7c6d0df97f10c11d1d0c50f413c40cc7f41d1ebecf44feb0ca2f26f1d4b7f41afdb1d3f1fb232dffb2dfd10001ff70c5e0001ffa2f6b1da448f4cbc0f14cf0e0c1d21f47a1df5ebdf0cb9f7d1c0c83c85d0df411468f41d41c5f0c441d10e44bf26f0e4c02df1e1e8f71a2df9b0e444f4d7f47d4b7f48a1df5ebdfda0001ff73c7d0df20969ab063b0e060cbddf014f914f0607df614f0607df0aa767aa7707ab07070747df714fab14f077b5f7b5f3547fb60dff2fbd15fb5fb4f31b47f89f47f14fb5f3ba02df44b5f7b5f711b5ffbb60df82f44b5f8b7510fb5fd5f401df8b2f70df337335638a0001ff47f3e0fbd3cbddf3011396311307abf355ebdf38b0763cf0001ffbd37735773f14f7015f3117764b440e70b1df37d5f34b7bda8ff2fbd15fbdbd735bd14fbd03bd11bd9a8f72f14bd011bd70721f75d5f101df8b0fd3c3fbdfde0fbd314ffd9d5ff1fb40001fffd3b73515fbddb1fd9c3f8c462df1fd0bdbdbfd79710fd5f001df7559f92c131ec6341722df434ec26f12c626f3ec6644ec11fb01f3c2df673ec66b644cbec1ecec36ec4ec626fff0df26fec1c68ec2e1bc01f5e4604df4758df0e4604df40e1cb0cb0118b08b00e4744df44000b40b0b10b0b40b0b10b2c46f0b40b0b10b3ba02df3b46f0b1fb8b5f2df0b8b0bb4f8b21f48b564df18b8b0b8b0b8bbf0df0b8bd2f8b 85))) (by decide +kernel)
def Zgq : List Zj := Zm Ze 512 10 [0x601020700a020801a,0x601298100a020801a,0x6010b0100a020801a,0x601138100a020801a,0x625008100a020801a,0x60a008100a020801a,0x608008100a020801a,0x628008100a020801a,0x31008100a020801a,0x35008100a020801a,0xf008100a020801a,0x30400408020801a,0x3008100a021001a,0x3008100a022b01a,0x3008100a021481a]
set_option maxHeartbeats 0 in
lemma ZnD : Zd Zg Zgq := capStep Zaa (Zl 120 652 0 (Zb Zh 713 (unW 0xdb1dbdb1dbc3ffd15d15d10b10be0f1db1dbe20001ff3bfd3bd5f2c10b0ba1db1fbdbe90001ff3b7fdaa2df3b6b2c41cb0b10f1db0bfd0b2c10bd5f0b2af4e0df1c0b8bddb131db63112cf1310b11db6d5f38c66d5f10b11fbdbdc2df6738c66b641cb0b1db0b368c10b61ba11df8c8c1c688cdb1dbdb1db1b85f45d10af40b40b75fdf1db1db3b1b930001ff2cf3b85f440bdb1db1fbdbcc2df3b7100001ff7a2df3b6b85f44cb0b10f1db0bac1df0b85f40b0b1b58f1b7d1c0b8cd0df161f11b152f7d152f141fc3fc3ffde0f1fa0001ff11eb150001ff1bfdbbfc3f41432df52ff0fbd752fde2dfbf0001ff9b52f10f152f1ad4e1df270dffd270dfc3f270df58f1e0df7270df7c52fdb1dbc3ffd136f16cf10b10bdb1db3bfd3b2c10b5a0001ff3b7fb6a2df3bedfb110bfb10f1db0bfd0b2c10b0bb6f7e0001ff70b00ffb970dfdbdb1368c3136f16cf131c1fdf0bdb16636c1fdf610bac2df3b36e8bdf6bc1fdffb11fb10f1db0b3d5fdf68c10b6311df8c0b79ffb080dfdbdb13db1663136f16cf101075fdf0e0f30b6df0e0f6e0f175fdf01f0001ff3b96911010f1db00b0601075fdf0e0fabe0f090db169c3f6c07df8c8c000001ff10bc3f38fe0f2c69d5fd5fc3fc3f8d2df63bfb59c3f766bf60dfbc10f59f25f25f96bf83f111df4b51fb2e18c18c189f11c5ffd11c3fe0f0e1eb1ba0001ff1d02df441fb19f1f75a2df9b4417bf152f10f11c0001ff1919a1df011df72090df9db1093b698c010b862df75fdf9014ffd99b58df3b7693b010f92d1df99b0f9970db13b93b93b3b8cfb10bbde0ffb3b9db3bfbfb93bfb3bfb10f59f93b3bfb11fb0e1fd0e1c04df8c1e0f0e12c2cf1f3441fb1966b4110f19cd0001ff4b22b0df93bdb1099fd631f8c0762df10b31f0b6df909c8f8c92c3b7b631f6b31f3b010f9bb1df2e94b03c0df3b3bdb1693bfd698cfb662df10bebfdfe0ffb69db8c3b3fbfb93bfb10f59f98c3b8cfb0e1fb0e1fd18c1173fe0f11b58dfd5f604df193b764b4110f11b1df19d5f94b0 93))) (by decide +kernel)
def Zgr : List Zj := Zm Ze 512 10 [0xf008100a021481a,0x3008100a650101a,0x3008100b370101a,0x3008100aea0101a,0x6010b0100a490101a,0x3008100a490101a,0x601020700a4b0101a,0x3040100a4b0101a,0x60a008100a2f0101a,0x3008100a2f0101a,0x6010b0100a1a0101a,0x60a008100a1a0101a,0x628008100a1a0101a,0x19008100a1a0101a,0xf008100a1a0101a]
set_option maxHeartbeats 0 in
lemma ZnE : Zd Zg Zgr := capStep Zaa (Zl 120 652 0 (Zb Zh 669 (unW 0x112c46ff2f146e170e10b11ecf1e82dfbd2c46f1e10b0e18b28b221f1e100f18b921df22e4bc01f44f2f43dddf4f2f43e14d62df4015f001fbcbdf4f2f40e1448b08b0564df4f2f410f110821df0192cc07df72f72ff2f2cbc40a8f38f161cb50a8f766b852df0a8fa8f6bc8b25f25f06bf83f21f4b5721df290df01fb9061f072ff2f9040340001ff101cb00ec2df760014fbd2e0eb0001ff0021f70691df004b0df02c1fb900bd31f72ff2f90dcf4031fea2df0101cb00631f6b31f00c8f72f00bedf0bedf0e0db1df0e021f4b028f02d0dfcb0b8b0b8b0bbc01f0b8b0c40001ffcb0bccb0db1cb8bcb0fb2dfcb70bccb6b000b00c001fab00a0cb08b08b08b021f001c0800421df049f01d0df00cccc001f3bab00a30001ff644f2d00cb2df76014f0c3e0eb0001ff0021f704f0001ff00441138f0e4ebedf4c5f4c5f482fdf40e1a71144001fc5f482fdf407110e47096fdf4c5f40e7121df0138f4782df144745c5f4473f1e164b400742b1df474b704d0dfcb0b8b0b8b1eec0b8b0530001ffcb0eccb0db1cb8bcb01d2dfcb70eccb6b000b01d0ecab004b0cb08b08b083f8b021f001c0800de0001ff09af03d0df02c02c01d31fec3b88fab00631f3c3b00da2df0631f6b31f0c8fec004b00cb1df0e021f4b028f00b8b98b9638b050f0b060101c8b0b0730b06b640cb00fb905ebdf328f0605ebdf0ce85abdf0e8aa769673b0aa76010fb920f01c76d06b640cb0090776d060001fe8cc0b71e4b0b0ebc0f74b4b10fb9ab0774b4b6b4b44b1c4b0d5f90d5f71e4bcb0ce85bf0e8db1dbc3ffd15d15d10b10be0f1db10cf3bfd3bd5f2c10b0b0a0001ff3b7fdba2df3bed2c110b0b10f1db0bfd0b2c10bd5f0b2afde0001ff70b00fbd 80))) (by decide +kernel)
def Zgs : List Zj := Zm Ze 512 10 [0x304004081a0101a,0x3008100a7e0101a,0x3008100a9a0101a,0x3008100a470101a,0xf008100a470101a,0x3008105a050101a,0x300810c2050101a,0x30081270050101a,0x6010207162050101a,0x3008111c050101a,0x30081060050101a,0x10207044050101a,0x81044050101a,0x30081044050101a,0x30081272050101a]
set_option maxHeartbeats 0 in
lemma ZnF : Zd Zg Zgs := capStep Zaa (Zl 120 652 0 (Zb Zh 644 (unW 0xdc0df3e163115d2e170e16b6e141e1e0f1ab1030bedf062e10b060118180e10ab011fb0e1fb1792df2c1170e16b1440e14141441e1fb19bd92c11fb140e1fb10b20b21181419a31df2340001ff060df17f1fb1fbed0001ff4bd0001ff4060df41abe90001ffab060df1fb43c0001ffb20df8bfb20df060df1fb41f0001ffb20df29f6e0df6344392df0e4060df42e11e473f0e40306114ab4b20df060447d4ea1df411440ab02e1a74410e470e46b0e410e470e40d411a7ac0d44ba0001ff0e4612df4110e72448480e4a47ae0001ff2ec0dfabaa7696710fb920f077ab06b60b0aa76040cb00b58df9077ab060cb0700e701c78ab80707891dfaba042fdf42fdf164392df12e451e164b0e473f1e400743547df4d00001ff474b730e179f1182f82f4410e470e46b4412e4b4f4110b5f082f44eb440b410fde82e1a74410e41c0e46b0e410e470e451f41107051f44c7f0e41b4be8798df3e82e14b6b4410e470e46b4412e4b4f411074b6b441c446cf4ae8784df3e8112c46ff2f7e170e10b1198f1292dfbd2c46f1e10b0e18b28b221f1e100f18b131df22e1bc01ff2f6e1a4e170e16b11c52df10bd001f1e1cb0e18b08b021f1e18101e0001ff0fc0df3e10e72ff2f7e14b4e170e16b11b52df10a8f072f73f1e1cb0e18b083f8b021f1e1810fd0001ff00d0df3e1bc01ff2f7e1db4e170e16b11fa0001ff10b22df001f2e1cb0e18b08b021f1e1810e21df0f2f1443e1411a8fbc1170e19b11840001ff1411bbd092dfbc11702df0e121f4110b20b2117c10bc21df2 72))) (by decide +kernel)
def Zdo : List Zj := Zm Ze 512 10 [0x300810b8050101a,0x6012281038050101a,0x6280081038050101a,0xf0081038050101a,0x3040045c050101a,0x300a6408050101a,0x6010b12808050101a,0x30092808050101a,0x30094c08050101a,0x6080085808050101a,0x32030085808050101a,0x1e030085808050101a,0xf0085808050101a,0x300b9c08050101a,0x300ac008050101a]
set_option maxHeartbeats 0 in
lemma Zki : Zd Zg Zdo := capStep Zaa (Zl 120 652 0 (Zb Zh 757 (unW 0xda0df7e171e1672f33e144e1d52df16311bc160401ef61e10b211811801ef621161b22e171e172f72f116b14411414411411fb19bd11fb1972f417cbdf110b211810b2419b41df27d8b0df139a2df3bac377b3eded37b7b3b2cacac7b130b2c331fed33bac37bc8feded332c7bed7b7b77b4d7f0001ff00fed7b7bed7bed28f7ba41dfeddb0df3b427df97b11050f3b3b1133a2dffb3b3b764bed6b331f31fed7b3b03b2cac18b31f03b33b3bc8feded4b07bed74c1df3b28b28f3bcb0df3b3b7b3b440530001ff3b3b110fb3bb5f631f31f6b82f31f82ff2f90ff0001ff40b3b8bb4fb4f31f0072df3b3b03bc8f82f82f3b4b010f8b3c1df3b28b928f3b3c7b0df3b9ac1f1f4401b1bf20001ffac731f64b3d6b7bfd0001ffc0fc5f7b04341b4bfcb331f9b31f019facc8f9b3d3ba0001ff4b1ba9f07eb7f0001ff27b7b3d28f941df1b4c0dfe40001ff3b316fbfb09f6736fbfb68c33bfb3af5a2df346cb2c6ebfdf8c6fb634b6db668c662c8cfb8c31c688c8c60e8c6741df8cc40001fffb909ffb798cfb90e8cfb6b9fbfb9ce2dff1f2c4fbcb98c8cab0e9bd4b9fb998c92c10f998c91c9898c98c99641df96b0df93bab909bd3b7b631f8c631f31f6b0be2df92c3b031f094b9c8f8c910f9eb1df994b0928f96c0dfbc2c0b316fb01f17f67362a8dfec6ec30bcb7e2dfbc346cbcb6cbcb62c634b6ec66ec66cb0eec31c68ecec6ececcb6541dfec44143e13d9b4414c5f0d1e49b411448bf4ac0d3d9b44da0001ff41144ee1df43d451f251f9b443d451ff31df21137113cf2e1427df7427df0e1ed4e173f0e1373312e0001ff0e10e7211bf0001ff100f0e17d31df2193c07df4b4b6cc792df64640d0e6a764b6b473f73f0338f73f066bc64b25f25f4b6bf83f4b1b64b6427df1164b1fb0e17414771151414173f0719547df4b716b1df1793e1f60df2c443cf11e470e46b44bcbdf13e4b4f40e13b15f3b2c44db44be0001ff410f110b20b2448441f0001ff40bb31df2 91))) (by decide +kernel)
def Zdp : List Zj := Zm Ze 512 10 [0x60a0089c08050101a,0xf0089c08050101a,0x300ce808050101a,0x30700408050101a,0x31c00408050101a,0x39d80408050101a,0x30980408050101a,0x60a1580408050101a,0x31580408050101a,0x34780408050101a,0x31280408050101a,0x6080500408050101a,0x32030500408050101a,0x6a030500408050101a,0x1e030500408050101a]
set_option maxHeartbeats 0 in
lemma Zkj : Zd Zg Zdp := capStep Zaa (Zl 120 652 0 (Zb Zh 770 (unW 0xe90df3b1103c2d3b1137affb3b7dbdf9766d30d3bed2d02d06f18ba0672df2d3b33bcbddf7a3b707a7b7f3b23a1df3baaaf6d90df61103c6614c2dffb66687df687df73e8bdf9664b66b3602d18b3c3fdf06614f366c3fdf7079f4bb7f62b8f2a1df66dc90df3b440c40001ff2d3b110fb2d687df687df72d66d2d3b82ff2f9040b3b8baf2dfb4f03b014fb5f0e3b7010f8bb7f3b291a1df3b0d0001ffeb890df2d91f1f440eb1b240001ffa66dac6dac9ba9e0001ff7d4341b6b0001ffcbc5f70351f01bb1f19f14f7aac3b9f71bf5f07ebb7f2a7a9cff51dfaa133f2dfbfb1b2dfbfb97f2dfbbc0001ff3b6bbdc3ffd2d510001fffb43bcbbdfa0001fff1ffdf1fc3f9c2df2dfb20f3bdb3b3be90001fffd3bc3f3b6e0001ff10f2dfb1c3b8bd070dffd070dfc3ff1fdc0001ff3b6f0001ff4c0001ff4a0dfab10fb9aa720f07769ab06b6672d040cb0aa7600fb9077ab06077fdf0701c78ab800e70707d91dfaba061ffb94dfb7917ffb9f50001fffb6b9c3ffdfbfb94fbcb97f2dff1ffdf1fc3fab99a9fb99fd9c3f9012df10f991c989e60df9e60df9f1f99d51df9790df9ab903b3b769c3f6909210001ff3b06f2df00914ffd9910f9cbf9970c91df991b7a0dfdb1b0f0bfbb2ff6f0b0c0bbcd4f1af6bbc1dbc0c1b0bcba7af41afcbcb7afc40001ffcbcb1f2dfbccb0b2cf20fbf0001ffeb300001ffcb2df200001ff0c640001ffbcacfc92dfcb03f0b1c03f83c81f0001ff03f03f0c03fbc21f03fcb03f5f0001ff7e0dfa1a8b1c8ba8ba779f8b50b8b6b56bf578b8b48bcb8baa70b8b8bfb0b8b132df5a7ed50b8bee810f110f0bfb50ea70b53d5014df014df6b53d572f2df0bcbaa4a1c50ea73d50b720001ffab8b2df032df50c0001ffa73d5a92dfcb6e8b88df0e8a5e81bba0df11bfb50ea76d56d56b56bf57b9f850001ff4530001ffcb56a0001ffad7fa76d57d0001ffbcf20f20f1c520fa76d5992dff02df6e8787df0e820f4e80e1441b2df11e474114b4b3e473f73f31f411034b4b4ab4114b4b4484844b4b444bab4b3e170e1332e1c04dfed1e133112c13312c0e10b21100f132113e41df2590df61f1f369404bc0e6766b4bc6cb3c04df6014f3600e64bcbf6270a91df66d 102))) (by decide +kernel)
def Zdq : List Zj := Zm Ze 512 10 [0xf0500408050101a,0x32200408050101a,0x32000408050101a,0x32800408050101a,0xf0400408050101a,0x33e80408050101a,0x62031400408050101a,0x32031400408050101a,0x39e00408050101a,0x33200408050101a,0x9e80408050101a,0xd80408050101a,0x4580408050101a,0x4680408050101a,0x180412050101a]
set_option maxHeartbeats 0 in
lemma Zkk : Zd Zg Zdq := capStep Zaa (Zl 120 652 0 (Zb Zh 634 (unW 0x1bbc0df1b1b7bad80f5d7b2d0001fff00001ff19feb7b8d0001ff2cf3cf262dfd7f0c0001ff7bbbbbd92df312df88bb5e8debdf0e8a171dba711a171cb1dba7ac0d1cb1a0e7a1a71baa171dba711a1710b1dba7ac0d10b1a0e7a1a7b61dfadbdb1db1dbabf02f11a9f1cb1cb1dbfc2dfd22dffa2df02f1cb1db02f2e0001ff02f02f1cb02fa61df9e0dfa171dba711a1710b1dba7eded10b4e879fdf1e844142e169b1e438f449b4114426f26fbbf46369b4322df41144848451f269b446961df2380dfab10fb9ac3b7b6967b7b3b040cb0acac060090ab7b06007b01c08ab807b083f61e0ab04460d2c5112cfb2ca2c72c66b82fc07df82f82ff2f2cbc4b4fb4f8bb60df38fb4f6e62df2c3bb60dfb60df2c4b510f8b25f25f26bf83f82f761df180df61160d66196a67366bc07df366bc2c10338fe0f2c60664b402df658b25f25f06bf83f6442d2df1442e1444b46b4673e473f41107064ab4114484840e70447ab05e1ed1ed1a71e1827df71e10d2e18bf1a7ac0d11da0001ff2e15f1df100f10e7211a17461df2aae16b1a8fbcf2f1e1a147e1b9f0e1732df10a0001ffbdea2dfbc3e1810b20b221f110b361df244140e1447411446b4a74410e470e40d4114454f4a7ac0d44f12df41144840e7244a471b22e172e16b1a8f2cf2f1441a1440e141411fb0e1fb19bd92c42e1810b20b221f419161df27d990df1348f3b30dac3ed3372db0f130ba3faa730d35e0001ff3bb68df7a7ac0e3b6f7a7750f58f00fa0e7a7a74c0001ff061dfaa 70))) (by decide +kernel)
def Zdr : List Zj := Zm Ze 512 10 [0x180408610101a,0x180408300101a,0x304004081c0101a,0x1820022e0101a,0x3040042c040101a,0x3040044e040101a,0x30402802040101a,0x30411002040101a,0x190002040101a,0x33e82002040101a,0x33202002040101a,0x310182002040101a,0x190182002040101a,0x350182002040101a,0xf0182002040101a]
set_option maxHeartbeats 0 in
lemma Zkl : Zd Zg Zdr := capStep Zaa (Zl 120 652 0 (Zb Zh 660 (unW 0x44e1827df170e19b0e10d1e1a71190f0e1c62df0e1a7ac0d117c0e1a1e10e727091df2b70df145e1a171e1e8bdf19b1e133d9b117d11b62df0e10e3c3fdf9b117c1179f1e151f2b8f39b3f81df244a1e4f2f11e4c5f4740e1449b40e14b4f4b4f4b60dfd40df44e90001ff40e14152df4f0fb5ffe2dfd40df447c410f114fe0001ff4d2f40b20b20be81df2280df145e1a173e19b3e133e0f15e0001ff0e11e3118f0001ff17c3e10b2323d81df24410e42e1c04df49b439b114426f26fad440d0001ff40e39b11445f0001ff47c1e451f239b3b81df244cf2df11e42e1443d49b4473f473f4371140d0001ff4373311445f0001ff47c1e40e727a81df241a17a471fb40da71fb4632dfa7ac0d1a4a0e7a7881dfaf2f1442e170e141e19b1a8fbd158f140e1432df1f0fbdee2dfa8f1121f41e17c1570df2570df2570df781df21b0a0dfebeb131beb431b3f2dfaa7351f3ac51fac39b33a73b1f3c0f1d0001ffc96df7a7ac337a7a7fa771b48f7caa0e7a70a0001ff681dfaa440e14410e44b2e482fdf744114c04df46b439b11419f43344722df439b110e451f2447c439b3481df21b0c0dfebebacac7b131beb431b8e2dfac377b331f9b33d9b37b9b389f30d0001ffac37bc8f9b3d9b7b3d7b8af3d7b7b77b1b4c0001ff7c3d7b7b9b28f7b381df3db4f41ac10d3d19b3d9b189f73f40d0001ffac0d3d9b13d21f45f0001ff3d51f3d51f9b51f181df3d442e1473f473f437445e2df11e4a2e482fdf71e49b41144542df43733110e40e724448f47c47081df2a1710da741a4740d10a0001ffa7ac0d4442df1a0e7a4a9fa7f71dfaa17151fa741a47451f1eb0001ffa73d51f4522df9e8 77))) (by decide +kernel)
def Zds : List Zj := Zm Ze 512 10 [0x260182002040101a,0x782002040101a,0x3050042c040281a]
set_option maxHeartbeats 0 in
lemma Zkm : Zd Zg Zds := capStep Zaa (Zl 120 652 0 (Zb Zh 143 (unW 0x9afab2c0dfab09ac3b7b0904b6d4b00607df7ab7b6c97df90c8f6d6b667b7b3b0e0acac0e06c97df07b028f0ab07b009c1dfabdc07b60e00e10d1ac0da71ccf12d0001ffa7ac0d1a1ae0001ffa0e7a7291dfaf2f1440e1443d49b40e14b4f4b4f4b60dfb5f441b46a0001ff40e14252df4f0fb5f0f2df2c4490f47c410f114f5f44d0001ff40b20b20b191df2 18))) (by decide +kernel)
set_option maxRecDepth 16384 in
def Zql : List Zj := (((Zgj ++ (Zgk ++ Zgl)) ++ ((Zgm ++ Zgn) ++ (Zgo ++ Zgp))) ++ (((Zgq ++ Zgr) ++ (Zgs ++ Zdo)) ++ ((Zdp ++ Zdq) ++ (Zdr ++ Zds))))
set_option maxRecDepth 16384 in
lemma Zkb : Zd Zg Zql := (Za (Za (Za Znw (Za Znx Zny)) (Za (Za Znz ZnA) (Za ZnB ZnC))) (Za (Za (Za ZnD ZnE) (Za ZnF Zki)) (Za (Za Zkj Zkk) (Za Zkl Zkm))))
def Zgt : List Zj := Zm Ze 512 11 [0x3008100a020301e,0x180408050101e,0x3008100a02030ea,0x3008100a0203132,0x3008100a0203162,0x3008100a020901a,0x3008100a021081a,0x3008100a020801a,0x3008100a4b0101a,0x3008100a1a0101a,0x30081038050101a,0x30085808050101a,0x30089c08050101a,0x30091408050101a,0x30500408050101a]
set_option maxHeartbeats 0 in
lemma ZnG : Zd Zg Zgt := capStep Zkb (Zl 120 213 0 (Zb Zh 763 (unW 0x1ba70dfdbab1bb2f1b1ba93f6df0fab4b6dac6da9fa40001ff2afab1bdaff5ff0fa7af6dab62f9e4dfae00001ffac41dfab6dab42f20fad1c20f1b1b8d3f20fa20f6d20f3c20ff0f42fad280dfd65dfdbaadbfba7aca4b7dbfbaa745fa90faa7ac0ddbfba7d4faa7ac0d4bfb6f7ae85df771c7877a7a7490dfa3c1acdb4660001ff175f4abc14bbb4b41cd0001ff4bc552df4bbb4b1740001ff5dacbc0001ff44dbcbb4b4db0001ffbc1bb4bbb1c48bb4b4b4bb4b54fbb1bc70df1b4dacdbab1b9afe8fabaacbb13f4bbbbb4be90001ffb30001ff8a0001ffb2facb9fab1be3fbb13f4bab710001ffc41dfabac9d2df4bbb4baba7f4bbb4bbb1c4b1ba7f8bbbb0e4bbb63cdf4b100001ffbbeb1cc14b50f4bdb4ccebfbf1b9f4a860001ffdcf44b4b414bf445f4fc2df4b1c0fab4dab4b4db0fc0f1f0f4b7d4b4b1c41b1b87d4b1f4bc7f300001ffeb1fb1fbcc72fd62dfdb5d1050001ff1cb1cbb1f1acbdb0001ff14bcb1ecffb5a0001ffc50001ff87f72f1cbacf1b1fcb1fb0b19f0b72fe82df1cb1c18cb0b53f900001ffaa70b0d70cdfa70bcb30fae30001ffabccbbd0001ffdb0ea7aca4b70b860001ffa7ac0d17fcbbf0001ffaa77a0e7a7a1c7877220001ffa1bdbfbebdbfbb0f8cdbe5ffb50fb0fd1f41f8c1f2dfdb3cdbe3f97feb8ce8fe10001ff2c0001fff40001ffafbb6febf4bfba9f7bf44ffb2b2dfdbfb8c42f0e8c54f8c42f620001ff1c8c8fbaa7ac0daca73c5daa7ac0d3c41f9e4dfa3caac0db1fc00001ff80fdb0ea7aca4b7bbf3cf0ea77a0e7a7a492df7d30001ffa1c7877d0b80f0becd1fec1b0bcb7d41fcbf0fbccb0b41f7d61f04fec4db0ff00001ffae0001ffdbc0f0b020001ffcb4cf630001ffacb5e0001ffbc4bcbec0becd7fecece82dfeccbec62ff30001ff1cec8cbccdba7dbdfbb4bbb4bdbfbeb1babb4bdbfb1babb4ba10001ff0b1b2df1c8e8e8f0e86cddfbb6cddf0e8b1f0e80c0001ff0e8aa7bb4bbb4b3c5daa7bb4b3c5da7bb4b3cea0df88e45df1c0e84d2df4e841fdb1e86a5dfbb6a5df0e86b0001ffb1f1e8cc0001ff0e85d0babb4bbb4b1b0bcbeb3cabb4b0b5d1babb4b200001ffcb00edf2e81c88e42df1c2e82b2dfdb2b2df0e88af0e8bb0e829f0e81bb0fb2f4dbb61fbb42f17fb0fc0fd1fa2fbb53f09ff0ff0fa2febbb7d35f4d893f853feb890f81b1babb4bbb4b50fb2f50fccabb4b50f93fad1babb4b3ce70df1c0e81c0e81c0e81c0e8ad4df1c88db0e8660001ff0e86b0001ffbb1e8401df0e8 114))) (by decide +kernel)
def Zgu : List Zj := Zm Ze 512 11 [0x30400408050101a,0x31400408050101a,0x310180408050101a,0x190180408050101a,0x350180408050101a,0xf0180408050101a,0x780408050101a,0x182002040101a]
set_option maxHeartbeats 0 in
lemma ZnH : Zd Zg Zgu := capStep Zkb (Zl 120 213 0 (Zb Zh 407 (unW 0x90f32feb1ba3c3dadb2f3daca4cf820001ff7e0001ffc10001ffebaff0001ff3da50fa3c06f0ea3da06f500001ffdbedacadb830001ffb90001ffa3faa9feddb440001ffa3fab0fed3c0001ff62fae8f0eaeda90fad4f500001ffd65dfdbaadb14bdbdb1eddbacadb14d1db1530001ff14cf1a10bdb14ddbdb149fdba3fa4cfed10b1c18dba119fdb0eaed10bad4f53f870dfdbdb1adbdb1db7d9dfbb4b4bbbbb4bdb1930001ff1db114cf10b158ddf4bdb14ddb149fdba21dfacbb58ddf4b10b1c18bb17dbdfbb4bbb6cddf4b4b1bb4bc90dfbbdb4adbdb1dbdb44bdbdb1db6b0001ff82fd62dfdb630001ff14cf40b443adf0bdb4440001ffdbdb1db0d0001ff140001ff6c0001ff82f489f0b1c48db2b2df1db0bf0f0b82f442f0b0b54f62f970dfdbdb1adbdb1dbdb14bdb1db7cf2cdb1a30001ff1db11dd0001ff10b10b1f2dfdbe3fdbabd4fab2c10b1c1c7fdb8db1db0b06f0b2c10b0b54f480dfdbacac0dacacabb4b555dfbb4b4b7af740001ff3cacac0dacac70cdfabb4bacf430001ffd7facac0dacacabb4b4c0001ffb6f4bbb1c4b4d2df4d2df8bb84cdf4bbb6a5df0e4bbb4b890dfbbdb461f141f1a13d3a0001ff4bbb40001ff4b3daca3af490f130fadafa9d0001ff43d3d1630001ff5d0001ff41b330001ffe3fac9f3dce0001ff47d42f14d1c41beb8d3f0ea3da4eb53fa44ff0f 63))) (by decide +kernel)
set_option maxRecDepth 16384 in
def Zqm : List Zj := (Zgt ++ Zgu)
set_option maxRecDepth 16384 in
lemma Zqn : Zd Zg Zqm := (Za ZnG ZnH)
def Zqo : List Zj := [([0, 1, 2, 3, 4, 5].map xN, 10, 2)]
set_option maxHeartbeats 0 in
lemma Zqp : Zd Zg Zqo := capStep Zqn (Zl 120 23 0 (Zb Zh 33 (unW 0x1badd1f3cbb5dbbb0fe5fadad80f41fbbc0fa2f90f41f1bbb50f1b1c1b1c1b1cbb1c1b1c1b33f 5))) (by decide +kernel)
lemma Zqq : Zd Zg [([0, 1, 2, 3, 4, 5].map xN, 10, 2)] := Zqp

def T_raw : Nat := 33579411537608816
def wit : Circuit := ⟨[⟨.or, [2,4]⟩, ⟨.and, [6,1]⟩, ⟨.or, [5,7]⟩, ⟨.not, [8]⟩, ⟨.and, [9,2]⟩, ⟨.and, [8,1]⟩, ⟨.or, [10,4]⟩, ⟨.and, [0,7]⟩, ⟨.and, [12,3]⟩, ⟨.or, [14,13]⟩, ⟨.not, [15]⟩, ⟨.or, [11,12]⟩, ⟨.and, [16,17]⟩], 18⟩
lemma wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
lemma wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := Zkf wit_legal (by decide +kernel)
lemma upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
lemma lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact ZdD (T := T_raw) (Tp := stop_T) (V := 13) (Lf := 10) (p0 := 4) (p1 := 12) (p2 := 14) (p3 := 15) (by decide +kernel) (by decide +kernel) stop_B (by change ZN true stop_R stop_T 10; exact stop_L) (by decide) Zqq h hlt

end PEqualNP.Outside.V_meta_127514__k13_aux

theorem PEqualNP.Outside.V_meta_127514__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (33579411537608816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (33579411537608816 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127514__k13_aux.upper, PEqualNP.Outside.V_meta_127514__k13_aux.lower⟩
