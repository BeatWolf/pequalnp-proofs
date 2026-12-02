import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127910__k14_aux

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
def Zcx (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
lemma Zab {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
lemma ZiW {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (Zcx d) b a := by
  rcases Zab h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, Zcx, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
lemma ZmO {u d} (h : allowed u d) : allowed u (Zcx d) ∧ Zcx (Zcx d) = d := by
  rcases Zab h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def ZV (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ ZV u target k (insert (bin d a b) U)
lemma ZV.stop {u} {target : Sig} (hp : proper target) : ZV u target 0 {target} := ⟨rfl, hp⟩
lemma ZV.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : ZV u target k (insert (bin d a b) U)) :
    ZV u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
lemma ZV.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), ZV u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (ZV.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : ZV u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (ZV.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : ZV u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma ZdP {u target k S} (h : ZV u target k S) : ∀ a ∈ S, proper a := by
  induction h using ZV.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma ZmP {u target k S} (h : ZV u target k S) : S.card ≤ k + 1 := by
  induction h using ZV.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma Zap (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma ZaD (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma Zak (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma Zau (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
lemma Zao {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
lemma ZbP (a : Sig) : nrm false a = a := rfl
lemma ZqK (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, Zak, Bool.not_true]
lemma ZmQ {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
lemma ZiX (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
lemma Zkl (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, Zak, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, ZiX]
lemma ZcD {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
lemma Zky {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact ZcD h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
lemma ZaR (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
lemma ZmR (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply Zao
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, ZaR, ha, hb, Zau, Zak, Bool.and_true, Bool.and_false,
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
def ZaK (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma ZiY (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Zao <;> intro i <;>
    simp only [Zau, Zap, ZaD, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma ZnP : neg zero = one ∧ neg one = zero := by decide
private lemma ZcW {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma Zkm {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := ZiY a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := ZiY b
  by_cases he : a = b
  · subst b
    left
    rcases Zab hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases ZcW ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases Zab hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases Zab hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases ZcW hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases Zab hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases Zab hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
lemma ZdQ (a : Sig) : nrm true a ≠ one := by
  intro h
  have := ZqK a
  rw [h, ZaD] at this
  exact Bool.noConfusion this
lemma Zhk {u w a b} (d : Bool) (ha : ZaK u w a) (hb : ZaK u w b) :
    ZaK u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := Zkm (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold ZaK
    simp only [ZbP] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := ZmR d a b
    unfold ZaK
    rw [eq]
    exact Zkm e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨ZdQ a, ZdQ b⟩)
lemma ZaT {u w} {v : Sig} (h : v = zero ∨ v = one) : ZaK u w v := by
  refine Or.inr fun hp => ?_
  have := Zky hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma Zdo {u} (w : List Sig) (i : Nat) : ZaK u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact ZaT (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
lemma ZnQ {w a} (h : ZaK true w a) : ZaK true w (neg a) := by
  unfold ZaK
  rwa [Zkl]
def ZL (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma ZnR (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ZL g = false) :
    ZaK u (w.map (nrm u)) (gv w g) ∨ (ZL g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : ZaK u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply Zao
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, ZaR, ZaD, Bool.and_true]; simp only [ite_true, ZaR, Zap, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (ZaT (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (Zdo w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact Zhk d (Zdo w i) (Zdo w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact ZaT (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, ZnP]))
    | cons i l => exact ZnQ (Zdo w i)
private lemma ZmS {u target} {w : List Sig} {z : Sig} {k S c} (h : ZV u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ ZV u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := ZdP h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : ZV u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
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
        exact ⟨_, _, Nat.le_refl _, ZV.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma ZmT (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (Zap _).symm
  | some a => rfl
private lemma ZqL (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, ZmT]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact ZaD _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [ZaR]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact Zap _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [ZaR]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [Zak, Zap]
    | cons a l => exact Zak _ _
private lemma ZiZ (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, ZqL i g w (hg g (List.mem_cons_self ..))]
abbrev ZA (R : Type) := R → Bool
def inv {R} (a : ZA R) : ZA R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : ZA R) : ZA R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : ZA R) : ZA R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def ZD {R} (a : ZA R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : ZA R) : Nat := by
  classical exact if ZD a then 1 else 0
noncomputable def mass {R} (xs : List (ZA R)) : Nat := (xs.map cost).sum
def Zk {R} (u : Bool) (pool : List (ZA R)) (v : ZA R) : Prop :=
  v ∈ pool ∨ ZD v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (ZA R)) := ∀ a ∈ xs, Zk u pool a
def ZH {R} (u : Bool) (roots : List (ZA R)) : Nat → List (ZA R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (ZA R)) (a b : ZA R), ZH u roots p bank ∧ Zk u bank a ∧
      Zk u bank b ∧ c = combine op a b :: bank
lemma ZH.start {R u} {roots : List (ZA R)} : ZH u roots 0 roots := rfl
lemma ZH.two {R u} {roots : List (ZA R)} {p bank a b} (op : Bool) (h : ZH u roots p bank)
    (ha : Zk u bank a) (hb : Zk u bank b) : ZH u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
lemma ZH.ind {R u} {roots : List (ZA R)} {motive : ∀ p bank, ZH u roots p bank → Prop}
    (start : motive 0 roots ZH.start)
    (two : ∀ {p bank a b} (op : Bool) (h : ZH u roots p bank) (ha : Zk u bank a)
      (hb : Zk u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (ZH.two op h ha hb))
    {p bank} (h : ZH u roots p bank) : motive p bank h := by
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
lemma Zbp {R} (a : ZA R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
lemma Zhl {R} (a : ZA R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
lemma Zax {R} {a : ZA R} (h : ZD a) : ZD (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
lemma ZaP {R} (a : ZA R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
lemma Zei {R} (a : ZA R) : cost (inv a) = cost a := by
  have : ZD (inv a) ↔ ZD a := ⟨fun h => ZaP a ▸ Zax h, Zax⟩
  by_cases h : ZD a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬ZD (inv a) from fun x => h (this.mp x), ite_false]
lemma ZaS {R u} {bank : List (ZA R)} {a} (hu : u = true) (h : Zk u bank a) : Zk u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (ZaP a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (Zax h))
  · exact Or.inl h
lemma ZhS {R} {a b : ZA R} (op) (h : ZD a) (g : ZD b) : ZD (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
lemma ZhT {R u} (op) {a b : ZA R} {bank}
    (h : ZD a ∨ ZD b) (ha : Zk u bank a) (hb : Zk u bank b) : Zk u bank (combine op a b) := by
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
lemma ZaE {R u} {bank v} (w : ZA R) (h : Zk u bank v) : Zk u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
lemma Zkz {R u} (roots : List (ZA R)) {p bank a b} (op) (hp : ZH u roots p bank)
    (ha : Zk u bank a) (hb : Zk u bank b) :
    ∃ q next, ZH u roots q next ∧ Zk u next (combine op a b) ∧
      (∀ v, Zk u bank v → Zk u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : ZD a ∨ ZD b
  · refine ⟨p, bank, hp, ZhT op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : ZD a <;> by_cases cb : ZD b
    · simp only [cost, ca, cb, ZhS op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬ZD a := fun h => c (Or.inl h)
    have cb : ¬ZD b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, ZH.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => ZaE _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
lemma Zer {R u} {bank : List (ZA R)} {d a b} (hd : allowed u d) (ha : Zk u bank a) (hb : Zk u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Zk u bank x ∧ Zk u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases Zab hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, ZaS hu hb, rfl, Zei b⟩
  · exact ⟨false, inv a, b, rfl, ZaS hu ha, hb, Zei a, rfl⟩
lemma ZdR {R u} (roots : List (ZA R)) {p bank a b} (d) (hd : allowed u d) (hp : ZH u roots p bank)
    (ha : Zk u bank a) (hb : Zk u bank b) :
    ∃ q next, ZH u roots q next ∧ Zk u next (comb d a b) ∧
      (∀ v, Zk u bank v → Zk u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := Zer hd ha hb
  rw [e, ← cx, ← cy]
  exact Zkz roots op hp hx hy
lemma Zay {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
lemma contraction {R u} {goal : ZA R} (nc : ¬ZD goal) {s ws}
    (h : Run u goal s ws) (roots : List (ZA R)) {p bank}
    (hp : ZH u roots p bank) (hs : supply u bank ws) :
    ∃ q next, ZH u roots q next ∧ Zk u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := ZdR roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases Zay hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Zay hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := Zhl a (kept kb b rest) ka
    have hlen' := Zhl b rest kb
    rw [Zbp] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [Zbp, Zbp]
    omega
def observe (a : Sig) : ZA Row := fun r => bit r a
def table (f : ZA Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
lemma Zaz (f : ZA Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
lemma Zbs (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact Zaz (observe v) ⟨j, hj⟩
lemma ZhU (f : ZA Row) : observe (table f) = f := by funext r; exact Zaz f r
lemma Zkn (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact Zak _ _
lemma ZfW (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, Zau, comb]; split_ifs <;> rfl
lemma ZcE {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
lemma ZaF {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
lemma ZaQ (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma ZaL (a b : Sig) (U : Finset Sig) :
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
lemma ZnS {u} {T : Sig} {k S} (h : ZV u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using ZV.ind generalizing v with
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
    have bm := ZaF kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := ZaF ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [ZaQ, ZaQ, er]
      exact ZaL a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, ZcE, ZcE, ZfW] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
lemma ZmU (f : ZA Row) : table (inv f) = neg (table f) := by
  rw [← Zbs (neg (table f)), Zkn, ZhU]
lemma ZjT (d : Bool) (f g : ZA Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply Zao; intro r; rw [Zaz, ZaR, Zaz, Zaz]; cases d <;> rfl
lemma Zbt {u} {bank : List (ZA Row)} {a} (h : Zk u bank a) :
    ZaK u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply ZaT
    cases b
    · exact Or.inl (Zao fun i => (Zaz _ i).trans (Zap i).symm)
    · exact Or.inr (Zao fun i => (Zaz _ i).trans (ZaD i).symm)
  · have := ZmU a
    refine Or.inl ?_
    rw [← Zkl, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
lemma ZfX {u} {roots : List (ZA Row)} {p bank}
    (h : ZH u roots p bank) {T k S} (run : ZV u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ ZV u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using ZH.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, ZjT] at sub
    have rep := Zhk d (Zbt ha) (Zbt hb)
    obtain ⟨k', S', hk, run', sub'⟩ := ZmS (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def Zag (a : Sig) : Bool := !(bit 0 a)
lemma ZqM {u} {w : List Sig} (h : w.all Zag = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact ZmQ (by have hw := List.all_eq_true.mp h a ha; simp only [Zag, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
lemma ZkA {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : Zag T = true) (nR : roots.all Zag = true)
    (h : ZH u (roots.map observe) p bank) (hit : Zk u bank (observe T)) :
    ∃ k S, k ≤ p ∧ ZV u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := Zbt hit
  rw [Zbs] at hm
  unfold ZaK at hm
  rw [ZmQ (by simp only [Zag, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := ZfX h (ZV.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, Zbs, List.map_id']
  rw [e, ZqM nR] at hs
  exact hs
lemma Zbc {u T k S} (h : ZV u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using ZV.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [Zau, Zau, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
lemma Zja {u T k S} (h : ZV u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := Zbc h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
lemma ZcX {u T k S} (h : ZV u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using ZV.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [Zau] at hp hn
      subst none
      rcases Zab hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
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
def ZpO (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, ZH u (roots.map observe) p bank → Zk u bank (observe T) → L ≤ p
def ZF (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬ZV u T k S
def ZcZ (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
lemma Zej {u roots T L} (hp : proper T) (nT : Zag T = true) (nR : roots.all Zag = true)
    (essential : ∀ a ∈ roots, ZcZ T roots a)
    (noRun : ZF u T L roots.toFinset) : ZpO u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := ZkA hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact Zja run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
lemma Zbd {v : Sig} (hv : proper v) : ¬ZD (observe v) := by
  rintro ⟨b, h⟩
  have hr : ZaK false [] v := by
    apply ZaT
    cases b
    · exact Or.inl (Zao fun i => (congrFun h i).trans (Zap i).symm)
    · exact Or.inr (Zao fun i => (congrFun h i).trans (ZaD i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
lemma ZmV (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
lemma ZkB (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def Zda (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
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
lemma ZR (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
lemma Zam (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
lemma ZaU (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
lemma nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
lemma ZaN (w p : Nat) : Zda w (Nat.pow 2 p) = w.testBit p := by
  unfold Zda
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [ZR, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [ZR, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
lemma ZfY (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply Zao; intro r; rw [Zau, ZG, ZG, ZG]
  by_cases h0 : o = 0
  · subst h0; exact ZR a b _
  by_cases h1 : o = 1
  · subst h1; exact Zam a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [ZaU, ZR]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [ZaU, ZR]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
lemma ZnT (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
lemma ZmW : W full = one := by
  apply Zao; intro r; rw [ZG, ZaD]; revert r; decide +kernel
lemma Zdp {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def Zai (R : List Nat) : List Sig := R.map fun i => W (xN i)
def ZJ (u : Bool) (R : List Nat) (T L : Nat) : Prop := ZpO u (Zai R) (W T) L
def Zu (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (Zai R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev ZzH (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ Zag (W T) = true ∧ (Zai R).Nodup ∧ (Zai R).all Zag = true ∧
  (∀ a ∈ Zai R, ZcZ (W T) (Zai R) a) ∧ proper (W T)
lemma ZbQ {T R E} (h : Zu T R E = true) : ZzH T R := by
  simp only [Zu, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ Zai R, ZcZ (W T) (Zai R) a := by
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
  · have : bit 0 (W T) = false := (ZG 0 T).trans h0; simp only [Zag, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (ZG 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [Zag, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, Zap, Zap] at hd; exact hd rfl
      · intro hh; rw [hh, ZaD, ZaD] at hd; exact hd rfl
lemma ZzI {u T R E K} (hB : Zu T R E = true) (h : ZF u (W T) K (Zai R).toFinset) :
    ZJ u R T (K + 1) := by
  have b := ZbQ hB
  exact Zej b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
lemma ZbA : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def Zal (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
lemma Zbq {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
lemma ZmX {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (Zal ws a b d ka kb).length ≤ cap →
      ZF u T (cap - 1) (Zal ws a b d ka kb).toFinset) :
    ZF u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using ZV.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := ZdP tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, Zbq (hn.erase _) b, Zbq hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [ZaQ, ZaQ, er, he, her]
      exact ZaL a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := ZaF kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (Zal ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, ZaF ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (Zal ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := ZmP tail
    have len : (Zal ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def ZcF (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def Zae (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def ZU (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def Zad (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
lemma ZcG (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((Zad rest a b z ka kb).map W).toFinset = (Zae rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [Zad, Zae, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
lemma Zes (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (Zad rest a b z ka kb).length = (Zae rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [Zad, Zae, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
lemma ZkC {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ Zad rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [Zad, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
lemma Zhm {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (Zae rest a b z ka kb).Nodup) :
    ((Zad rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((Zad rest a b z ka kb).map W).toFinset.card = (Zae rest a b z ka kb).length := by
    rw [ZcG, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, Zes]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
lemma ZbJ : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (ZbJ h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
lemma Zjb {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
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
lemma Zhn {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := Zjb h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => Zdp (h2 x hx) (h2 y hy) e⟩
def Zo (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, ZF u (W T) k (s.map W).toFinset
lemma Zn (u T k) : Zo u T k [] := fun _ h => by cases h
private lemma Zav {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || ZU z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || ZU z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact ZmW))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
lemma Zp {u R T E K W'} (hB : Zu T R E = true) (hI : Zo u T K W')
    (h : W'.contains (R.map xN) = true) : ZJ u R T (K + 1) := by
  apply ZzI hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [Zai, List.map_map, Function.comp_def] using this
def Zi {R S : Type} (rows : S → R) (a : ZA R) : ZA S := fun r => a (rows r)
lemma ZhV {R S : Type} (rows : S → R) (k : Bool) (a : ZA R) (ws) :
    (kept k a ws).map (Zi rows) = kept k (Zi rows a) (ws.map (Zi rows)) := by cases k <;> rfl
lemma Zbu {R S : Type} (rows : S → R) (d) (a b : ZA R) :
    Zi rows (comb d a b) = comb d (Zi rows a) (Zi rows b) := by unfold comb; split_ifs <;> rfl
lemma Zjc {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (Zi rows goal) s (ws.map (Zi rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, ZhV, Zbu] at ih ⊢; exact Run.two op hd ka kb ih
lemma Zet {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬ZD (Zi rows goal)) {roots : List (ZA S)} {p bank L}
    (hp : ZH u roots p bank) (hs : supply u bank (ws.map (Zi rows)))
    (hl : ∀ q bs, ZH u roots q bs → Zk u bs (Zi rows goal) → L ≤ q) :
    L + mass (ws.map (Zi rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (Zjc rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev Zx := Nat × Nat × List Nat × Bool
def Za (u : Bool) (R : List Nat) (T : Nat) (s : Zx) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ Zai R, Zk u (roots.map observe) (Zi f (observe a))) ∧
    ¬ZD (Zi f (observe (W T))) ∧
    ∀ p bank, ZH u (roots.map observe) p bank → Zk u bank (Zi f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def Zeu : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && Zeu xs
lemma ZmY {l : List Nat} (h : Zeu l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [Zeu, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def ZbB : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => ZbB vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
lemma ZcH (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
lemma ZnU (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    ZbB vs w r < 64 := by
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
lemma ZbL (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (ZbB vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [ZbB, ih _ _ hni, Zam, ZcH, decide_eq_false hne, Bool.and_false, Bool.or_false]
lemma Zjd (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (ZbB vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [ZbB, List.getElem_cons_zero]
      rw [ZbL vs _ _ v hv_not, Zam, ZcH, hw v (List.mem_cons_self ..), ZkB, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [ZbB, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [Zam, ZcH, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def Zje (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  Zeu vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := ZbB vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
lemma Ze {u R T E R' E' G d L vs w flip} (_hB : Zu T R E = true) (hB' : Zu G R' E' = true)
    (hL : ZJ u R' G L) (h : Zje u R T R' G d vs w flip = true) : Za u R T (d, L, vs, flip) := by
  have b' := ZbQ hB'
  simp only [Zje, ZmV, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := ZmY hnd
  let f : Row → Row := fun r => ⟨ZbB vs w r.val, ZnU vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := ZG _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ Zai R, Zk u ((Zai R').map observe) (Zi f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : Zi f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, ZG, ZbA ⟨vs[j], hi6⟩ (f r), ZbA ⟨j, hj6⟩ r]
        exact Zjd vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : Zi f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, ZbA ⟨i, hi6⟩ (f r)]
        exact ZbL vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, Zai R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : Zi f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, ZG]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact Zbd b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : Zi f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, ZG]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => Zbd b'.2.2.2.2.2 (by rw [← ZaP (observe (W G))]; exact Zax hc)
  · cases flip
    · have obs : Zi f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, ZG]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : Zi f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, ZG]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := ZaS hu ha
      rw [ZaP] at ha'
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
def Zjf (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => Zjf u (bif ZcF u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def Zjg (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : ZA Row := Zi f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (ZA Row)) (P : List Nat) : Prop := ∀ v ∈ P, Zk u bank (RF f v)
lemma ZbM (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := ZG _ _
lemma ZfZ {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [ZG] at h; rw [ZbM, ZbM]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
lemma Zga {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [ZbM]; exact Nat.zero_testBit _
lemma ZmZ {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
lemma ZvY {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [ZG] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [ZbM, ZbM]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
lemma ZkD {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : ZD (RF f v) := by
      rw [← ZfZ dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, Zga]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, ZmZ dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
lemma ZzJ {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Zk u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← ZfZ dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, Zga]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, ZmZ dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, ZvY dom] at e
    have e' := ZaS hu e; rwa [ZaP] at e'
lemma Zna {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : ZcF u o = true) (hr : ZH u roots p bank) (hP : PS u f bank P)
    (ha : Zk u bank (RF f a)) (hb : Zk u bank (RF f b)) :
    ∃ next, ZH u roots (p + 1) next ∧ PS u f next P ∧ Zk u next (RF f (nb o a b)) ∧ ∀ v, Zk u bank v → Zk u next v := by
  obtain ⟨e, he, heq⟩ := ZnT u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [ZfY, heq, ZfW, Zbu]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := Zer (d := e) he ha hb
  refine ⟨_, ZH.two op hr hx hy, fun v hv => ZaE _ (hP v hv), ?_, fun v hv => ZaE _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
lemma Zko {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Zk u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, Zga⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
lemma Znb {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : ZH u roots p bank)
    (hP : PS u f bank P) : ∃ next, ZH u roots (p + cs.length) next ∧ PS u f next (Zjf u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, ZH u roots (p + 1) next ∧ PS u f next (bif ZcF u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : ZcF u c.1
      · refine ⟨_, ZH.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => ZaE _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := Zna c.1 _ _ ho hr hP (Zko hP c.2.1) (Zko hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev Zah := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def ZaG (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then ZaG u d P vs (Nat.add acc 1)
    else if avD u d P m then ZaG u d P vs acc
    else none
def ZbR (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def Zgb (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : Zah) : Bool :=
  match ZaG u c.1 c.2.2.2 rest 0 with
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
lemma ZbN {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Zk u bank (RF f v) :=
  ZzJ dom hP (by simpa only [av, avD] using h)
lemma ZbC {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), ZaG u d P l acc = some s0 →
      (∀ v ∈ l, Zk u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [ZaG, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold ZaG at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := ZbC dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact ZbN dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := ZbC dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ZbN dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
lemma Zkp {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, Zbp]; exact Nat.add_le_add (ZkD dom v) ih
lemma Zho {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (ZA Row)) :
    ZbR d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [ZbR, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (ZkD dom a) _
lemma Zkq (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((Zae rest a b z ka kb).map observe).map (Zi f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [Zae, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def ZcI (u : Bool) (_R : List Nat) (T : Nat) (c : Zah) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (ZA Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬ZD (Zi f (observe (W T))) ∧ ZH u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, ZH u (roots.map observe) p bank → Zk u bank (Zi f (observe (W T))) → c.2.1 ≤ p
lemma Znc {u R T c k rest a b o ka kb} (hc : ZcI u R T c) (ho : ZcF u o = true)
    (nd : (Zae rest a b (nb o a b) ka kb).Nodup)
    (h : Zgb u k rest a b (nb o a b) ka kb c = true) :
    ZF u (W T) k (Zae rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold Zgb at h
  cases hr0 : ZaG u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := ZbC dom hP rest 0 s0 hr0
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
        (sumc c.1 rest + cn c.1 (nb o a b)) + (ZbR c.1 ka a + ZbR c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = ZbR c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = ZbR c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', ZH u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Zk u bank' (RF f (nb o a b)) ∧
        (∀ v, Zk u bank v → Zk u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (ZbR c.1 ka a + ZbR c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := Zna o a b ho hr hP (ZbN dom hP ha') (ZbN dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, ZbN dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((Zae rest a b (nb o a b) ka kb).map observe).map (Zi f)) := by
      rw [Zkq]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Zk u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact ZbN dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact ZbN dom r2 (hka rfl)
        · exact kb' v hv
    have bound := Zet f (ZnS run _ nd rfl) nc r1 supp lo
    rw [Zkq, Zbp] at bound
    have m1 := Zho dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := Zho dom kb b (rest.map (RF f))
    have m3 := Zkp dom rest
    have m4 := ZkD dom (nb o a b)
    omega
def ZE (u : Bool) (Z : List Zx) (c : Nat × List (Nat × Nat × Nat)) : Zah :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, Zjf u (Zjg s.1 s.2.2.1) c.2)
lemma Zs {u R T} {Z : List Zx} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, Za u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (ZE u Z), ZcI u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (Zjg (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [ZfZ dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := Znb q.2 (ZH.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [ZE, Nat.zero_add] using b1, b2, lo⟩
def Zbi (_l : List Nat) (v : Nat) : Nat := v
lemma Znd : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (Zbi l a) = W (Zbi l b) → W a = W b := by
  intro l hl a b h
  exact h
def ZhW (_T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && l.isEmpty
lemma ZkE {u T k} (l : List Nat) (hT : ZhW T l = true) (s : List Nat)
    (h : ZF u (W T) k ((s.map (Zbi l)).map W).toFinset) : ZF u (W T) k (s.map W).toFinset := by
  rw [show (s.map (Zbi l)) = s from List.map_id s] at h
  exact h
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Empty
abbrev KwM := Empty
def Zv (q : KwD) : KwM := q
def ZkF (_T : Nat) (_q : KwD) : Bool := false
def Zne (_l : List Nat) (_q : KwM) : Bool := false
lemma ZnV {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : ZkF T q = true) (h : Zne l (Zv q) = true) : ZF false (W T) k (l.map W).toFinset := by
  cases q
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
lemma ZcY (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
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
lemma Zgc (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := ZcY (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
lemma Zbj {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
lemma ZaO (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := Zgc b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
lemma ZdS {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
lemma Zjh {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [ZR, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
lemma ZdT {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← Zjh hv]
  rw [ZaO, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
lemma Zbe {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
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
def ZW (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (ZW N m) (Nat.pow 2 N))
lemma Zdb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (ZW N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [ZW, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := Zdb N m x hx
    change x * (1 + ZW N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (ZW N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * ZW N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + ZW N m * x * 2 ^ N < 2 ^ N + ZW N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = ZW N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * ZW N m + 1) * 2 ^ N := by rw [Nat.mul_comm (ZW N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
lemma Zdc (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (ZW N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (ZW N (m + 1)) = 2 ^ N * Nat.mul x (ZW N m) + x := by
      change x * (1 + ZW N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (ZW N m)]
      rw [Nat.mul_comm (ZW N m) x, Nat.mul_comm (x * ZW N m) (2 ^ N)]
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
      exact Zdc N m x hx i' j (by omega) hj
def Zaj (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif Zda w m then blkM else 0) (Nat.mul (Zaj blkM pow2N w ms) pow2N)
lemma Zji (N w : Nat) : ∀ P : List Nat,
    Zaj (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, Zaj, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := Zji N w ps
    simp only [List.map_cons, Zaj, List.length_cons, Nat.succ_mul, ZaN]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change Zaj (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
lemma Zjj (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (Zaj (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, Zaj, Zam, ZaN]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (Zaj (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (Zaj (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show Zaj (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          Zaj (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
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
      change (Zaj (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show Zaj (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        Zaj (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact Zjj N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def ZO (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif Zda w m then 1 else 0) (Nat.mul (ZO w ms) 2)
lemma Zcu (w : Nat) : ∀ Q : List Nat, ZO w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, ZO, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := Zcu w qs
    simp only [List.map_cons, ZO, List.length_cons, Nat.pow_succ, ZaN]
    change ((bif w.testBit q then 1 else 0) ||| (ZO w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
lemma ZdU (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (ZO w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, ZO, Zam, ZaN]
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
      exact ZdU w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
lemma Zgd {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    ZF uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := Zbe hlt hne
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
  · obtain ⟨v, hv, hvp, hvq⟩ := ZcX run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [ZG]; exact hpi.2) (by rw [ZG]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [ZG] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := Zbc run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [ZG, ZG, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [ZG, ZG]; exact hw0 x hx
def ZcJ : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: ZcJ 15 [x] xs
  | n + 1, acc, x :: xs => ZcJ n (x :: acc) xs
def Zd (l : List α) : List (List α) := ZcJ 16 [] l
lemma Znf {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ ZcJ k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold ZcJ at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold ZcJ at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold ZcJ at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
lemma Zng {l b : List α} {x : α} (hb : b ∈ Zd l) (hx : x ∈ b) : x ∈ l := by
  rcases Znf hb hx with h | h
  · cases h
  · exact h
def ZbD (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
lemma Zdd {l : List α} {i : Nat} {x : α} (h : ZbD (Zd l) i = some x) : x ∈ l := by
  unfold ZbD at h
  cases hb : nth (Zd l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact Zng (ZbJ hb) (ZbJ h)
abbrev ZC := List Zah × List KwD × List (List Nat) × List Nat × List Nat
def ZC.cuts (t : ZC) : List Zah := t.1
def ZC.kws (t : ZC) : List KwD := t.2.1
def ZC.perms (t : ZC) : List (List Nat) := t.2.2.1
def ZC.mts (t : ZC) : List Nat := t.2.2.2.1
def ZC.xts (t : ZC) : List Nat := t.2.2.2.2
def Zev (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List Zah)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match ZbD cuts i with
    | some c => Zgb u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match ZbD kwms (Nat.sub i n0) with
      | some q => Zne (Zad rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), ZbD nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := Zad rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => ZU w s) else kd.all (fun w => ZU (Zbi l w) s))
    | _, _ => false
def ZT : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match ZT ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def ZbE (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List Zah)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if Zev u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def Zac (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List Zah)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match ZbE u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match ZbE u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match ZbE u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  ZbE u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def ZaA (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List Zah)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || ZU z0 s then some hs
      else Zac true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || ZU z1 s then some hs1
      else Zac true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || ZU z2 s then some hs2
      else Zac true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || ZU z3 s then some hs3
    else Zac true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || ZU z0 s then some hs
      else Zac false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || ZU z1 s then some hs1
    else Zac false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def Zek (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List Zah)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match ZaA u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => Zek u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def Zge (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List Zah)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match Zek u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => Zge u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def ZvZ (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := Zaj blkM pow2N w PM
  let vw := Nat.mul (ZO w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def ZkG (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List Zah)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(ZU T s)) then none
  else
    let winfo := s.map (ZvZ u blkM pow2N repM allM PM QM)
    Zge u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (ZT winfo) 0 hs
def ZbS (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List Zah)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match ZkG u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => ZbS u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev Zz (u : Bool) (R : List Nat) (T : Nat) (t : ZC) : Prop :=
  (∀ c ∈ t.cuts, ZcI u R T c) ∧ t.kws.all (ZkF T) = true ∧ t.perms.all (ZhW T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def Zew (T : Nat) (t : ZC) : Bool :=
  t.kws.all (ZkF T) && t.perms.all (ZhW T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
lemma Zw {u R T t} (hc : ∀ c ∈ t.cuts, ZcI u R T c) (h : Zew T t = true) : Zz u R T t := by
  simp only [Zew, ZmV, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
lemma ZkH {u R T t k next o rest a b ja jb i} (ht : Zz u R T t)
    (hn : ∀ s ∈ next, ZF u (W T) k (s.map W).toFinset)
    (ho4 : ZcF u o = true) (nk : (Zae rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ Zad rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : Zev u k t.cuts.length (t.cuts.length + t.kws.length) next.length (Zd t.cuts) (Zd (t.kws.map Zv)) t.perms (Zd next) rest a b (nb o a b) ja jb i = true) :
    ZF u (W T) k (Zae rest a b (nb o a b) ja jb).toFinset := by
  unfold Zev at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : ZbD (Zd next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ Zad rest a b (nb o a b) ja jb, ZU (Zbi l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (ZbJ hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [ZhW, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← ZcG]
          apply ZkE l hsym
          have hsub : (((Zad rest a b (nb o a b) ja jb).map (Zbi l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((Zad rest a b (nb o a b) ja jb).map (Zbi l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (Zbi l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, Znd l hlt5 he⟩
            exact hgen _ (Zhm nk)
          have hcard : (s.map W).toFinset.card ≤ (((Zad rest a b (nb o a b) ja jb).map (Zbi l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (Zdd hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : ZbD (Zd (t.kws.map Zv)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← ZcG]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (Zdd hg)
          have hqok : ZkF T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (Zad rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [Zes]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [Zae, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact ZnV (Zhm nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : ZbD (Zd t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact Znc (ht.1 q (Zdd hg)) ho4 nk hi
def ZaV (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def ZK (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
lemma Zex (u : Bool) (P Q : List Nat) : ZK u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
lemma ZY {u P Q m1 m2 l1 l2} (h1 : ZK u P Q m1 l1) (h2 : ZK u P Q m2 l2) :
    ZK u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [Zam, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
lemma ZaB {u P Q x} (hx : ZaV u P Q x) : ZK u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
lemma ZqN (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (ZO w (Q.map (Nat.pow 2))) (ZW Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    ZaV u P Q (w, Zaj (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (Zaj (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (Zaj (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := Zaj (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (ZO w (Q.map (Nat.pow 2))) (ZW N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := Zji N w P
  have hvw : vw < 2 ^ (M * N) := Zdb N M (ZO w (Q.map (Nat.pow 2))) (Zcu w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact ZdS
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := Zjj N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [Zdc N M (ZO w (Q.map (Nat.pow 2))) (Zcu w Q) i j hi hj, ZdU w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, ZdT hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, ZR, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, ZaU, etu, etv']
    simp only [↓reduceIte]
lemma Zhp (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, ZaV u P Q x) →
    ZK u P Q ((ZT ws).headD 0) (ws.map Prod.fst)
  | [], _ => Zex u P Q
  | x :: xs, hxs => by
    have ih := Zhp u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := ZaB (hxs x (List.mem_cons_self ..))
    unfold ZT
    cases hs : ZT xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [Zam, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact ZY hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using ZY hx ih
lemma Zey {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    ZK u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
lemma Zez {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    ZK u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ ZdS
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [ZR, ZdT hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [ZaU, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
lemma Zaw (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (Zae rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [Zae, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
lemma ZcK {u : Bool} {R : List Nat} {T0 : Nat} {t : ZC} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : Zz u R T0 t) (hn : ∀ sx ∈ next, ZF u (W T0) k (sx.map W).toFinset)
    (ho4 : ZcF u o = true) (nk : (Zae (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ Zad (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : ZK u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (Zae (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : ZbE u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zd t.cuts) (Zd (t.kws.map Zv)) t.perms (Zd next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    ZF u (W T0) k (Zae (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold ZbE at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : Zev u k t.cuts.length (t.cuts.length + t.kws.length) next.length (Zd t.cuts) (Zd (t.kws.map Zv)) t.perms (Zd next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact ZkH ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact Zgd ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
lemma Zjk {u : Bool} {R : List Nat} {T0 : Nat} {t : ZC} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : Zz u R T0 t) (hn : ∀ sx ∈ next, ZF u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : ZK u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : ZK u t.mts t.xts kaM [a]) (hkb : ZK u t.mts t.xts kbM [b])
    (hkz : ZK u t.mts t.xts kz [nb o a b])
    (hchk : Zac u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zd t.cuts) (Zd (t.kws.map Zv)) t.perms (Zd next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    ZF u (W T0) k (Zae (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : ZcF u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [ZcF, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (Zae (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := ZaF jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, ZaF ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases Zay hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases Zay h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ Zad (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases ZkC hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold Zac at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := Zd t.cuts
  set kwms := Zd (t.kws.map Zv)
  set nx := Zd next
  set m0 := Nat.lor kRest kz
  cases h1 : ZbE u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : ZbE u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : ZbE u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact ZcK ht hn opk nk sub rlen_eq hfit (ZY hkR hkz) (Zaw (prefWs ++ bsWs) a b z false false) hchk
        · exact ZcK ht hn opk nk sub rlen_eq hfit (by have h := ZY (ZY hkR hkz) hkb; rwa [List.append_assoc] at h) (Zaw (prefWs ++ bsWs) a b z false true) h3
        · exact ZcK ht hn opk nk sub rlen_eq hfit (by have h := ZY (ZY hkR hkz) hka; rwa [List.append_assoc] at h) (Zaw (prefWs ++ bsWs) a b z true false) h2
        · exact ZcK ht hn opk nk sub rlen_eq hfit (by have h := ZY (ZY hkR hkz) (ZY hka hkb); rwa [List.append_assoc] at h) (Zaw (prefWs ++ bsWs) a b z true true) h1
lemma ZjU {u : Bool} {R : List Nat} {T : Nat} {t : ZC} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : Zz u R T t) (hn : ∀ sx ∈ next, ZF u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : ZaV u t.mts t.xts (a, ua, va, kaM)) (hb : ZaV u t.mts t.xts (b, ub, vb, kbM))
    (hkR : ZK u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : ZaA u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zd t.cuts) (Zd (t.kws.map Zv)) t.perms (Zd next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    ZF u (W T) k (Zae (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    Zjk ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (ZaB ha) (ZaB hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold ZaA at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZU (Nat.land a b) s then some hs
        else Zac false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zd t.cuts) (Zd (t.kws.map Zv)) t.perms (Zd next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := Zav hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZU (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := Zey (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [ZR, ZR, Zam, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [ZR, ZR]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := Zav hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZU (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := Zey (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [ZR, Zam, ZR, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [Zam, Zam]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZU (Nat.land a b) s then some hs
        else Zac true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zd t.cuts) (Zd (t.kws.map Zv)) t.perms (Zd next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZU (Nat.lor a b) s then some hs1
          else Zac true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (Zd t.cuts) (Zd (t.kws.map Zv)) t.perms (Zd next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || ZU (Nat.xor a (Nat.land a b)) s then some hs2
            else Zac true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (Zd t.cuts) (Zd (t.kws.map Zv)) t.perms (Zd next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := Zav hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZU (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := Zez (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [ZR, ZR]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := Zav hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZU (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := Zez (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [Zam, Zam]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := Zav hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || ZU (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := Zez (u := true) (z := nb 2 a b) (@Zbj ua ub _ ha.1) (@Zbj va vb _ ha.2.1) (fun i j hi hj => by
              rw [ZaO, ZaO, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [ZaU, ZR, ZaU, ZR]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := Zav hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || ZU (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := Zez (u := true) (z := nb 3 a b) (@Zbj ub ua _ hb.1) (@Zbj vb va _ hb.2.1) (fun i j hi hj => by
              rw [ZaO, ZaO, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [ZaU, ZR, ZaU, ZR]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
lemma Zkr {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List Zah)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, ZaV u P Q x) → ZK u P Q prefK prefWs →
    Zek u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (ZT ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      ZK u P Q kRest (pW ++ bW) ∧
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
      have hhd : ZaV u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, ZaV u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := Zhp u P Q tl htl
      unfold Zek at hgo
      cases hst : ZT tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), ZT l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold ZT; cases ZT tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : ZT (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold ZT; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : ZK u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := ZY hkP hsf_cov
        cases hpk_eq : ZaA u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : ZK u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := ZY (ZaB hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : Zek u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (ZT tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
lemma ZqO {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List Zah)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, ZaV u P Q x) → ZK u P Q prefK prefWs →
    Zge u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (ZT ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        ZK u P Q kRest (pW ++ bW) ∧
        ZaA u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        ZK u P Q kRest (pW ++ bW) ∧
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
      have hhd : ZaV u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, ZaV u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold Zge at hgo
      cases hst : ZT tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), ZT l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold ZT; cases ZT tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : ZT (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold ZT; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : Zek u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : Zek u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (ZT tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := Zkr tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := Zkr tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : ZK u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := ZY (ZaB hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : Zge u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (ZT tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
lemma Zwa {u R T E t k next s hs hs_out} (hB : Zu T R E = true) (ht : Zz u R T t)
    (hn : ∀ sx ∈ next, ZF u (W T) k (sx.map W).toFinset)
    (h : ZkG u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZW t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (Zd t.cuts) (Zd (t.kws.map Zv)) t.perms (Zd next) s hs = some hs_out) :
    ZF u (W T) (k + 1) (s.map W).toFinset := by
  have b := ZbQ hB
  unfold ZkG at h
  dsimp only at h
  cases hpre : asc s && !(ZU T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := Zhn ha
    have lt := (Zjb ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := Zdp (lt x hx) b.1 e; subst this
      have : ZU x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (ZvZ u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (ZW t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, ZaV u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact ZqN u t.mts t.xts (lt w hw)
    apply ZmX ndW hTm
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
    have hgo' : Zge u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (Zd t.cuts) (Zd (t.kws.map Zv)) t.perms (Zd next)
        s [] winfo s (ZT winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := ZqO winfo s [] 0 hs hs_out hfst.symm hwinfo (Zex u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        ZaV u t.mts t.xts (p1, u1, v1, k1) → ZaV u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        ZK u t.mts t.xts kRest (pW ++ bW) →
        ZaA u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zd t.cuts) (Zd (t.kws.map Zv)) t.perms (Zd next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        ZF u (W T) k (Zae (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact ZjU ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold Zal at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (ZfY d a c) fits
      have e : (Zal (s.map W) (W a) (W c) d ka kb).toFinset = (Zae (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold Zal Zae; rw [ZfY]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold Zal at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := ZmO hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [ZfY]; exact (ZiW hd _ _).symm) fits
      have e : (Zal (s.map W) (W a) (W c) d ka kb).toFinset = (Zae (pW ++ bW) c a (nb (Zcx d) c a) kb ka).toFinset := by
        unfold Zal Zae; rw [ZfY, ZiW hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
lemma Zde {u R T E t k next} (hB : Zu T R E = true) (ht : Zz u R T t)
    (hn : ∀ sx ∈ next, ZF u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    ZbS u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZW t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (Zd t.cuts) (Zd (t.kws.map Zv)) t.perms (Zd next) Ws hs = true →
    Zo u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold ZbS at hl
    cases h1 : ZkG u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZW t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (Zd t.cuts) (Zd (t.kws.map Zv)) t.perms (Zd next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact Zwa hB ht hn h1
      · exact Zde hB ht hn ss hs' hl st hst
def Znh (t : ZC) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (ZW t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def Zy (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : ZC)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List Zah)) (kwms : List (List KwM)) : Prop :=
  Zu T R E = true ∧ Zz u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = ZW t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = Zd t.cuts ∧ kwms = Zd (t.kws.map Zv)
lemma Zt {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : Zu T R E = true) (ht : Zz u R T t)
    (hc : Znh t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    Zy u R T E t n0 n1 blkM M N pow2N repM allM PM QM (Zd t.cuts) (Zd (t.kws.map Zv)) := by
  simp only [Znh, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
lemma Zf {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : Zy u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : Zo u T k next) (hnl : nl = next.length) (hnx : nx = Zd next)
    (h : ZbS u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    Zo u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact Zde hB ht hI Wpart hs h
def ZeA (cs : List (List Nat)) (i : Nat) : Nat :=
  match ZbD cs i with | some v => v | none => 0
def Zjl : List Nat → List Nat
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
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: Zjl ws
def Zgf (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => Zgf v n (v :: acc)
def ZbF (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := ZeA pal b
      ZbF pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := ZeA pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        ZbF pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            ZbF pal prev n rest2 (Zgf prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else ZbF pal prev n rest (Zgf prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := ZeA pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            ZbF pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            ZbF pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            ZbF pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            ZbF pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def Zb (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  ZbF pal 0 tokens (Zjl ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def ZZ : List Sig := Zai [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (ZZ.getD i.val zero)
lemma ZqP : List.ofFn (fun i : Fin 6 => ZZ.getD i.val zero) = ZZ := rfl
lemma sampled (r : Row) : List.ofFn (sample r) = ZZ.map (bit r) := by rw [← ZqP, List.map_ofFn]; rfl
lemma Zni : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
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
lemma Zhq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (ZG r (xN 0)).trans (ZbA 0 r)
  | ⟨1, _⟩ => exact (ZG r (xN 1)).trans (ZbA 1 r)
  | ⟨2, _⟩ => exact (ZG r (xN 2)).trans (ZbA 2 r)
  | ⟨3, _⟩ => exact (ZG r (xN 3)).trans (ZbA 3 r)
  | ⟨4, _⟩ => exact (ZG r (xN 4)).trans (ZbA 4 r)
  | ⟨5, _⟩ => exact (ZG r (xN 5)).trans (ZbA 5 r)
lemma Znj (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (Zhq r)
  rw [he]; exact Zni r
lemma Zjm (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [ZG]; simp only [fOf, Znj]
lemma Zks (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates ZZ).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← ZmT, ZiZ _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def ZhX (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
lemma Zjn (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (ZhX b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [Zhq]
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
lemma ZjV (x : Fin 6 → Bool) :
    sample (ZhX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [Zjn]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
lemma ZjW {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates ZZ).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates ZZ).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← ZjV x]
  change (C.wires (List.ofFn (sample (ZhX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← Zks C h C.output (ZhX (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', Zjm]
lemma Znk (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
lemma ZaH (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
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
      exact Znk g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma Zbf (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, ZL g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [ZL, h, Bool.true_eq_false] at this
private lemma ZeB (gs : List Gate) (h : gs.countP ZL = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ ZL g = true ∧
      (∀ x ∈ pre, ZL x = false) ∧ (∀ x ∈ post, ZL x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : ZL g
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
      have hz0 : gs.countP ZL = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : ZL x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma ZbT (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma ZbU (p q : Nat) (hle : p &&& q = p) :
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
private lemma ZeC {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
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
private lemma Zbv (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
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
private lemma Zjo (gs : List Gate) :
    gs.countP ZL + gs.countP (fun q => !ZL q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases ZL g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def ZkI (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
def ZI (T : Sig) : Nat → Nat → Nat → Finset Sig → Prop
  | 0, _, _, S => S = {T} ∧ proper T
  | n + 1, k, m, S => (S = {T} ∧ proper T) ∨
      (∃ (U : Finset Sig) (a b : Sig) (d : Nat), d < 2 ∧ 0 < k ∧ S = insert a (insert b U) ∧ proper a ∧ proper b ∧
        a ≠ b ∧ bin d a b ∉ insert a (insert b U) ∧ ZI T n (k - 1) m (insert (bin d a b) U)) ∨
      (∃ (U : Finset Sig) (a : Sig), 0 < m ∧ S = insert a U ∧ proper a ∧ neg a ∉ insert a U ∧
        ZI T n k (m - 1) (insert (neg a) U))
lemma ZI.ind {T : Sig} {motive : Nat → Nat → Finset Sig → Prop}
    (stop : ∀ k m, proper T → motive k m {T})
    (two : ∀ {k m U a b d}, d < 2 → 0 < k → proper a → proper b → a ≠ b → bin d a b ∉ insert a (insert b U) →
      motive (k - 1) m (insert (bin d a b) U) → motive k m (insert a (insert b U)))
    (one : ∀ {k m U a}, 0 < m → proper a → neg a ∉ insert a U → motive k (m - 1) (insert (neg a) U) →
      motive k m (insert a U)) :
    ∀ {n k m S}, ZI T n k m S → motive k m S := by
  intro n
  induction n with
  | zero => intro k m S h; obtain ⟨rfl, hp⟩ := h; exact stop k m hp
  | succ n ih =>
    intro k m S h
    rcases h with ⟨rfl, hp⟩ | ⟨U, a, b, d, hd, hk, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm, rfl, ha, hf, t⟩
    · exact stop k m hp
    · exact two hd hk ha hb hab hf (ih t)
    · exact one hm ha hf (ih t)
lemma ZI.stop' {T : Sig} (n k m : Nat) (hp : proper T) : ZI T n k m {T} := by
  cases n
  · exact ⟨rfl, hp⟩
  · exact Or.inl ⟨rfl, hp⟩
lemma ZI.two' {T : Sig} {n k m U a b d} (hd : d < 2) (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hf : bin d a b ∉ insert a (insert b U)) (t : ZI T n k m (insert (bin d a b) U)) :
    ZI T (n + 1) (k + 1) m (insert a (insert b U)) :=
  Or.inr (Or.inl ⟨U, a, b, d, hd, Nat.succ_pos _, rfl, ha, hb, hab, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
lemma ZI.one' {T : Sig} {n k m U a} (ha : proper a) (hf : neg a ∉ insert a U)
    (t : ZI T n k m (insert (neg a) U)) : ZI T (n + 1) k (m + 1) (insert a U) :=
  Or.inr (Or.inr ⟨U, a, Nat.succ_pos _, rfl, ha, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
lemma ZI.mono {T : Sig} : ∀ {n k m S}, ZI T n k m S → ∀ {k' m'}, k ≤ k' → m ≤ m' → ZI T n k' m' S := by
  intro n
  induction n with
  | zero => intro k m S h k' m' _ _; exact h
  | succ n ih =>
    intro k m S h k' m' hk hm
    rcases h with h | ⟨U, a, b, d, hd, hk0, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm0, rfl, ha, hf, t⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨U, a, b, d, hd, by omega, rfl, ha, hb, hab, hf, ih t (by omega) hm⟩)
    · exact Or.inr (Or.inr ⟨U, a, by omega, rfl, ha, hf, ih t hk (by omega)⟩)
lemma ZI.proper_mem {T : Sig} {n k m S} (h : ZI T n k m S) : ∀ x ∈ S, proper x := by
  refine ZI.ind (motive := fun _ _ S => ∀ x ∈ S, proper x) ?_ ?_ ?_ h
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
lemma ZI.size {T : Sig} {n k m S} (h : ZI T n k m S) : S.card ≤ k + 1 := by
  refine ZI.ind (motive := fun k _ S => S.card ≤ k + 1) ?_ ?_ ?_ h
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
lemma ZI.diff {T : Sig} {n k m S} (h : ZI T n k m S) :
    ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a := by
  refine ZI.ind (motive := fun _ _ S => ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a) ?_ ?_ ?_ h
  · intro _ _ _ r s hd; exact ⟨T, Finset.mem_singleton_self _, hd⟩
  · intro k m U a b d _ _ _ _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · by_cases ea : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), fun eb => hne ?_⟩
        rw [Zau, Zau, ea, eb]
      · exact ⟨a, Finset.mem_insert_self _ _, ea⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv), hne⟩
  · intro k m U a _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · refine ⟨a, Finset.mem_insert_self _ _, fun e => hne ?_⟩
      rw [Zak, Zak, e]
    · exact ⟨v, Finset.mem_insert_of_mem hv, hne⟩
def LeS (S : Finset Sig) (r s : Row) : Prop := ∀ e ∈ S, bit r e = true → bit s e = true
lemma Zdq {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2) {r s : Row}
    (h : LeS (insert a (insert b U)) r s) : LeS (insert (bin d a b) U) r s := by
  intro e he hr
  rcases Finset.mem_insert.mp he with rfl | he
  · have ha := h a (Finset.mem_insert_self _ _)
    have hb := h b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    rw [Zau] at hr ⊢
    have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl
    · simp only [ite_true, Bool.and_eq_true] at hr ⊢; exact ⟨ha hr.1, hb hr.2⟩
    · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true] at hr ⊢
      exact hr.imp ha hb
  · exact h e (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he)) hr
lemma ZI.markov {T : Sig} {n k m S} (h : ZI T n k m S) :
    (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False) := by
  refine ZI.ind (motive := fun _ m S => (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False)) ?_ ?_ ?_ h
  · intro _ _ _
    refine ⟨fun _ r s hl hr => hl T (Finset.mem_singleton_self _) hr, ?_⟩
    intro _ r1 r2 _ _ h12 _ _ t1 t2 _ _
    rw [h12 T (Finset.mem_singleton_self _) t1] at t2; exact Bool.noConfusion t2
  · intro k m U a b d hd _ _ _ _ _ ih
    exact ⟨fun hm r s hl => ih.1 hm r s (Zdq hd hl),
      fun hm r1 r2 r3 r4 h12 h23 h34 => ih.2 hm r1 r2 r3 r4 (Zdq hd h12) (Zdq hd h23) (Zdq hd h34)⟩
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
        · rw [Zak, e2]; rfl
        · exact sub h12 e he hr
      have := mono r1 r2 l t1; rw [t2] at this; exact Bool.noConfusion this
    · have e3 : bit r3 a = true := ha h23 e2
      have l : LeS (insert (neg a) U) r3 r4 := by
        intro e he hr
        rcases Finset.mem_insert.mp he with rfl | he
        · rw [Zak, e3] at hr; exact Bool.noConfusion hr
        · exact sub h34 e he hr
      have := mono r3 r4 l t3; rw [t4] at this; exact Bool.noConfusion this
noncomputable def fmass (f : Row → Row) (S : Finset Sig) : Nat := ∑ s ∈ S, cost (Zi f (observe s))
lemma ZaW (f : Row → Row) (x : Sig) (V : Finset Sig) :
    fmass f (insert x V) ≤ cost (Zi f (observe x)) + fmass f V := by
  classical
  by_cases hx : x ∈ V
  · rw [Finset.insert_eq_of_mem hx]; omega
  · unfold fmass; rw [Finset.sum_insert hx]
lemma Zdf (f : Row → Row) {x : Sig} {V : Finset Sig} (hx : x ∉ V) :
    fmass f (insert x V) = cost (Zi f (observe x)) + fmass f V := by
  classical
  unfold fmass; rw [Finset.sum_insert hx]
lemma Zaq (f : Row → Row) (a : Sig) :
    Zi f (observe (neg a)) = inv (Zi f (observe a)) := by
  rw [Zkn]; rfl
lemma ZI.contract {T : Sig} {n k m S} (h : ZI T n k m S) (f : Row → Row)
    (nc : ¬ZD (Zi f (observe T))) :
    ∀ {roots : List (ZA Row)} {p bank}, ZH true roots p bank →
      (∀ s ∈ S, Zk true bank (Zi f (observe s))) →
      ∃ q next, ZH true roots q next ∧ Zk true next (Zi f (observe T)) ∧ q + fmass f S ≤ p + k := by
  refine ZI.ind (motive := fun k _ S => ∀ {roots : List (ZA Row)} {p bank}, ZH true roots p bank →
      (∀ s ∈ S, Zk true bank (Zi f (observe s))) →
      ∃ q next, ZH true roots q next ∧ Zk true next (Zi f (observe T)) ∧ q + fmass f S ≤ p + k) ?_ ?_ ?_ h
  · intro k _ _ roots p bank hp hs
    refine ⟨p, bank, hp, hs T (Finset.mem_singleton_self _), ?_⟩
    unfold fmass; rw [Finset.sum_singleton]; simp only [cost, nc, ite_false]; omega
  · intro k m U a b d hd hk _ _ _ hf ih roots p bank hp hs
    have ha := hs a (Finset.mem_insert_self _ _)
    have hb := hs b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨q1, n1, r1, hz, inc, le1⟩ := ZdR roots d (Or.inl hd) hp ha hb
    rw [← Zbu, ← ZfW] at hz le1
    have hs' : ∀ s ∈ insert (bin d a b) U, Zk true n1 (Zi f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hz
      · exact inc _ (hs s (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm)))
    obtain ⟨q, nx, r2, hT, le2⟩ := ih r1 hs'
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Zdf f hu] at le2
    have m1 := ZaW f a (insert b U)
    have m2 := ZaW f b U
    exact ⟨q, nx, r2, hT, by omega⟩
  · intro k m U a _ _ hf ih roots p bank hp hs
    have hs' : ∀ s ∈ insert (neg a) U, Zk true bank (Zi f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · rw [Zaq]; exact ZaS rfl (hs a (Finset.mem_insert_self _ _))
      · exact hs s (Finset.mem_insert_of_mem hm)
    obtain ⟨q, nx, r2, hT, le2⟩ := ih hp hs'
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Zdf f hu, Zaq, Zei] at le2
    have m1 := ZaW f a U
    exact ⟨q, nx, r2, hT, by omega⟩
def ZaX (T Tp : Nat) : Bool := Nat.blt T (2 ^ 64) && (Nat.beq T Tp || Nat.beq T (Nat.xor Tp full))
lemma ZeD {x : Nat} : W (Nat.xor x full) = neg (W x) := by
  apply Zao; intro r; rw [Zak, ZG, ZG, ZaU]
  have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
  rw [hfr]; cases x.testBit r.val <;> rfl
lemma Zdr {T Tp : Nat} (h : ZaX T Tp = true) : W T = W Tp ∨ W T = neg (W Tp) := by
  simp only [ZaX, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with e | e
  · exact Or.inl (by rw [Nat.eq_of_beq_eq_true e])
  · exact Or.inr (by rw [Nat.eq_of_beq_eq_true e, ZeD])
lemma Zhr {T Tp : Nat} (h : ZaX T Tp = true) (f : Row → Row) {bank : List (ZA Row)}
    (ha : Zk true bank (Zi f (observe (W T)))) : Zk true bank (Zi f (observe (W Tp))) := by
  rcases Zdr h with e | e
  · rwa [← e]
  · rw [e, Zaq] at ha
    have := ZaS rfl ha; rwa [ZaP] at this
lemma Zwb {T Tp : Nat} (h : ZaX T Tp = true) (f : Row → Row)
    (nc : ¬ZD (Zi f (observe (W Tp)))) : ¬ZD (Zi f (observe (W T))) := by
  rcases Zdr h with e | e
  · rwa [e]
  · rw [e, Zaq]; intro hc; exact nc (ZaP (Zi f (observe (W Tp))) ▸ Zax hc)
def Zel (k : Nat) (l : List Nat) (c : Zah) : Bool :=
  match ZaG true c.1 c.2.2.2 l 0 with
  | none => false
  | some s0 => Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s0)
lemma ZkJ (f : Row → Row) {l : List Nat} (nd : (l.map W).Nodup) :
    fmass f (l.map W).toFinset = mass (l.map (RF f)) := by
  classical
  unfold fmass mass
  rw [List.sum_toFinset _ nd, List.map_map, List.map_map]
  rfl
lemma ZnW {R : List Nat} {T Tp k : Nat} {l : List Nat} {c : Zah} (hc : ZcI true R Tp c) (hr : ZaX T Tp = true)
    (nd : (l.map W).Nodup) (h : Zel k l c = true) : ∀ n m, ¬ZI (W T) n k m (l.map W).toFinset := by
  intro n m run
  obtain ⟨f, roots, bank, dom, nc, hreach, hP, lo⟩ := hc
  unfold Zel at h
  cases hr0 : ZaG true c.1 c.2.2.2 l 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h
    simp only [Nat.blt_eq, Nat.add_eq] at h
    obtain ⟨h1, hs0⟩ := ZbC dom hP l 0 s0 hr0
    have hs : ∀ s ∈ (l.map W).toFinset, Zk true bank (Zi f (observe s)) := by
      intro s hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      exact h1 x hx
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract f (Zwb hr f nc) hreach hs
    have hb := lo q nx r2 (Zhr hr f hT)
    rw [ZkJ f nd] at le2
    have := Zkp dom l
    omega
def tbP (w r : Nat) : Bool := Zda w (Nat.pow 2 r)
lemma Znl (w r : Nat) : tbP w r = w.testBit r := ZaN w r
def ZeE (T m p q : Nat) (l : List Nat) : Bool :=
  Nat.blt p 64 && Nat.blt q 64 && tbP T p && !(tbP T q) &&
  l.all (fun e => bif Nat.beq m 0 then (!(tbP e p) || tbP e q) else (tbP e p == tbP e q))
lemma Zjp {T k m p q : Nat} {l : List Nat} (h : ZeE T m p q l = true) :
    ∀ n, ¬ZI (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [ZeE, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', List.all_eq_true, Znl] at h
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
def Zdg (T m c : Nat) (l : List Nat) : Bool :=
  let r1 := c % 64
  let r2 := c / 64 % 64
  let r3 := c / 4096 % 64
  let r4 := c / 262144 % 64
  Nat.ble m 1 && tbP T r1 && !(tbP T r2) && tbP T r3 && !(tbP T r4) &&
  l.all (fun e => (!(tbP e r1) || tbP e r2) && (!(tbP e r2) || tbP e r3) && (!(tbP e r3) || tbP e r4))
lemma Zhs {T k m c : Nat} {l : List Nat} (h : Zdg T m c l = true) :
    ∀ n, ¬ZI (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [Zdg, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', List.all_eq_true, Znl, Bool.or_eq_true] at h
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
def ZkK (T p q : Nat) : Bool := Nat.blt p 64 && Nat.blt q 64 && tbP T p && !(tbP T q)
def ZkL (m p q : Nat) (l : List Nat) : Bool :=
  l.all (fun e => bif Nat.beq m 0 then (!(tbP e p) || tbP e q) else (tbP e p == tbP e q))
lemma ZnX {T m p q : Nat} {l : List Nat} (h1 : ZkK T p q = true) (h2 : ZkL m p q l = true) :
    ZeE T m p q l = true := by
  unfold ZeE; unfold ZkK at h1; unfold ZkL at h2; rw [h1, h2]; rfl
def Zjq (T c : Nat) : Bool :=
  tbP T (c % 64) && !(tbP T (c / 64 % 64)) && tbP T (c / 4096 % 64) && !(tbP T (c / 262144 % 64))
def Zjr (m c : Nat) (l : List Nat) : Bool :=
  Nat.ble m 1 && l.all (fun e => (!(tbP e (c % 64)) || tbP e (c / 64 % 64)) && (!(tbP e (c / 64 % 64)) || tbP e (c / 4096 % 64)) &&
    (!(tbP e (c / 4096 % 64)) || tbP e (c / 262144 % 64)))
lemma Znm {T m c : Nat} {l : List Nat} (h1 : Zjq T c = true) (h2 : Zjr m c l = true) :
    Zdg T m c l = true := by
  unfold Zjq at h1; unfold Zjr at h2; unfold Zdg
  simp only [Bool.and_eq_true] at h1 h2 ⊢
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := h1
  obtain ⟨b1, b2⟩ := h2
  exact ⟨⟨⟨⟨⟨b1, a1⟩, a2⟩, a3⟩, a4⟩, b2⟩
def Zbg (w : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => bif Nat.beq x w then xs else x :: Zbg w xs
def Zkt (s : List Nat) (k m a b : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  [0, 1].flatMap fun o =>
    let z := nb o a b
    bif Nat.beq z 0 || Nat.beq z full || ZU z s then [] else
    [true, false].flatMap fun ka => [true, false].map fun kb => (z :: kept ka a (kept kb b rest), k - 1, m)
def Zku (s : List Nat) (k m a : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  let z := Nat.xor a full
  bif ZU z s then [] else
  [true, false].map fun ka => (z :: kept ka a rest, k, m - 1)
def Zcy (s : List Nat) (k m : Nat) : List (List Nat × Nat × Nat) :=
  (bif Nat.blt 0 k then s.flatMap (fun a => s.flatMap (fun b =>
      bif Nat.blt a b then Zkt s k m a b (Zbg b (Zbg a s)) else [])) else []) ++
  (bif Nat.blt 0 m then s.flatMap (fun a => Zku s k m a (Zbg a s)) else [])
abbrev Zm := List Nat × Nat × Nat
def Zcz (T : Nat) (cuts : List Zah) (D : List Zm) (CH : List Nat) (kid : List Nat) (k m h : Nat) : Bool :=
  bif Nat.blt h cuts.length then (match nth cuts h with | some c => Zel k kid c | none => false) else
  let h1 := h - cuts.length
  bif Nat.blt h1 D.length then (match nth D h1 with
    | some e => Nat.ble k e.2.1 && Nat.ble m e.2.2 && Nat.beq e.1.length kid.length && kid.all (fun x => ZU x e.1)
    | none => false) else
  let h2 := h1 - D.length
  bif Nat.blt h2 4096 then ZeE T m (h2 / 64) (h2 % 64) kid else
  match nth CH (h2 - 4096) with
  | some c => Zdg T m c kid
  | none => false
def ZhY (T : Nat) (CP : List Nat) (kid : List Nat) (m : Nat) : Bool :=
  CP.any (fun c => bif Nat.blt c 4096 then ZkL m (c / 64) (c % 64) kid else Zjr m (c - 4096) kid)
def ZhZ (T : Nat) (CP : List Nat) : Bool :=
  CP.all (fun c => bif Nat.blt c 4096 then ZkK T (c / 64) (c % 64) else Zjq T (c - 4096))
def Zbr (T : Nat) (cuts : List Zah) (D : List Zm) (CH CP : List Nat) : List (List Nat × Nat × Nat) → List Nat → Option (List Nat)
  | [], hs => some hs
  | (kid, k, m) :: ks, hs =>
    bif Nat.blt (k + 1) kid.length || ZhY T CP kid m then Zbr T cuts D CH CP ks hs else
    match hs with
    | [] => none
    | h :: hs' => bif Zcz T cuts D CH kid k m h then Zbr T cuts D CH CP ks hs' else none
def Zia (T : Nat) (cuts : List Zah) (D : List Zm) (CH CP : List Nat) (e : Zm) (hs : List Nat) : Option (List Nat) :=
  bif asc e.1 && !(ZU T e.1) then Zbr T cuts D CH CP (Zcy e.1 e.2.1 e.2.2) hs else none
def Zeo (T : Nat) (cuts : List Zah) (D : List Zm) (CH CP : List Nat) : List Zm → List Nat → Bool
  | [], _ => true
  | e :: es, hs => match Zia T cuts D CH CP e hs with
    | none => false
    | some hs' => Zeo T cuts D CH CP es hs'
def ZpP (WS : List (List Nat)) (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, c => bif Nat.beq c 0 then [] else ZeA WS (c % B - 1) :: ZpP WS B f (c / B)
def Zr (WS : List (List Nat)) (B t : Nat) (cs : List Nat) : List Zm :=
  cs.map (fun c => (ZpP WS B 16 (c / 4), t - c % 4, c % 4))
def unW (n : Nat) : Nat → List Nat
  | 0 => []
  | f + 1 => n % 18446744073709551616 :: unW (n / 18446744073709551616) f
def Zq (nc nD : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | p, h :: hs =>
    bif Nat.ble 1048576 h then (nc + (p + (h - 1048576) - 128)) :: Zq nc nD (p + (h - 1048576) - 128) hs
    else h :: Zq nc nD (bif Nat.ble nc h && Nat.blt h (nc + nD) then h - nc else p) hs
def ZpQ (T : Nat) (e : Zm) : Prop := ∀ n, ¬ZI (W T) n e.2.1 e.2.2 (e.1.map W).toFinset
def Zg (T : Nat) (D : List Zm) : Prop := ∀ e ∈ D, ZpQ T e
lemma ZeF (T : Nat) : Zg T [] := fun _ h => by cases h
lemma Zc {T D1 D2} (h1 : Zg T D1) (h2 : Zg T D2) : Zg T (D1 ++ D2) := by
  intro e he; rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact h2 e h
lemma ZbO {T cuts D CH CP} : ∀ (ks : List (List Nat × Nat × Nat)) (hs r : List Nat),
    Zbr T cuts D CH CP ks hs = some r → ∀ x ∈ ks, (Nat.blt (x.2.1 + 1) x.1.length || ZhY T CP x.1 x.2.2) = true ∨
      ∃ h, Zcz T cuts D CH x.1 x.2.1 x.2.2 h = true
  | [], _, _, _ => fun _ hx => by cases hx
  | (kid, k, m) :: ks, hs, r, hc => by
    intro x hx
    unfold Zbr at hc
    cases he : (Nat.blt (k + 1) kid.length || ZhY T CP kid m)
    · rw [he] at hc; simp only [Bool.cond_false] at hc
      cases hs with
      | nil => cases hc
      | cons h hs' =>
        simp only at hc
        cases hh : Zcz T cuts D CH kid k m h
        · rw [hh] at hc; cases hc
        · rw [hh] at hc; simp only [Bool.cond_true] at hc
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inr ⟨h, hh⟩
          · exact ZbO ks hs' r hc x hx
    · rw [he] at hc; simp only [Bool.cond_true] at hc
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl he
      · exact ZbO ks hs r hc x hx
lemma ZnY {R : List Nat} {Tp T : Nat} {cuts : List Zah} {D : List Zm} {CH CP : List Nat}
    (hraw : ZaX T Tp = true) (hcuts : ∀ x ∈ cuts, ZcI true R Tp x) (hD : Zg T D) (hH : ZhZ T CP = true)
    {kid : List Nat} {k m : Nat} (nd : (kid.map W).Nodup)
    (h : (Nat.blt (k + 1) kid.length || ZhY T CP kid m) = true ∨ ∃ h, Zcz T cuts D CH kid k m h = true) :
    ∀ n, ¬ZI (W T) n k m (kid.map W).toFinset := by
  intro n run
  rcases h with h | ⟨hh, h⟩
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · have := run.size
      rw [List.toFinset_card_of_nodup nd, List.length_map] at this
      simp only [Nat.blt_eq] at h; omega
    · obtain ⟨c, hcm, hc⟩ := List.any_eq_true.mp h
      have hh := List.all_eq_true.mp hH c hcm
      cases hb : Nat.blt c 4096
      · rw [hb] at hc hh; exact Zhs (Znm hh hc) n run
      · rw [hb] at hc hh; exact Zjp (ZnX hh hc) n run
  unfold Zcz at h
  cases hb : Nat.blt hh cuts.length
  · rw [hb] at h; simp only [Bool.cond_false] at h
    cases hb1 : Nat.blt (hh - cuts.length) D.length
    · rw [hb1] at h; simp only [Bool.cond_false] at h
      cases hb2 : Nat.blt (hh - cuts.length - D.length) 4096
      · rw [hb2] at h; simp only [Bool.cond_false] at h
        cases hn : nth CH (hh - cuts.length - D.length - 4096) with
        | none => rw [hn] at h; exact Bool.noConfusion h
        | some c => rw [hn] at h; exact Zhs h n run
      · rw [hb2] at h; simp only [Bool.cond_true] at h
        exact Zjp h n run
    · rw [hb1] at h; simp only [Bool.cond_true] at h
      cases hn : nth D (hh - cuts.length) with
      | none => rw [hn] at h; exact Bool.noConfusion h
      | some e =>
        rw [hn] at h
        simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨hk, hm⟩, hl⟩, hsub⟩ := h
        have de := hD e (ZbJ hn)
        have sub : (kid.map W).toFinset ⊆ (e.1.map W).toFinset := by
          intro v hv
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          have := hsub x hx
          simp only [ZU, List.any_eq_true] at this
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
      exact ZnW (hcuts c (ZbJ hn)) hraw nd h n m run
lemma ZcL {w : Nat} (hw : w < 2 ^ 64) : ∀ (l : List Nat), (∀ x ∈ l, x < 2 ^ 64) →
    (Zbg w l).map W = (l.map W).erase (W w)
  | [], _ => rfl
  | x :: xs, h => by
    have ih := ZcL hw xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases e : x = w
    · subst e; simp only [Zbg, Nat.beq_refl, Bool.cond_true, List.map_cons, List.erase_cons_head]
    · have ne : W x ≠ W w := fun h' => e (Zdp (h x (List.mem_cons_self ..)) hw h')
      simp only [Zbg, nbeq e, Bool.cond_false, List.map_cons]
      rw [List.erase_cons_tail (by simpa only [beq_iff_eq] using ne), ih]
lemma Zjs (w : Nat) : ∀ (l : List Nat), ∀ x ∈ Zbg w l, x ∈ l
  | [], _, h => by cases h
  | y :: ys, x, h => by
    unfold Zbg at h
    cases hb : Nat.beq y w
    · rw [hb] at h; simp only [Bool.cond_false] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (Zjs w ys x h)
    · rw [hb] at h; simp only [Bool.cond_true] at h
      exact List.mem_cons_of_mem _ h
lemma Znn {d : Nat} (hd : d < 2) (a b : Sig) : bin d a b = bin d b a := by
  have : d = 0 ∨ d = 1 := by omega
  rcases this with rfl | rfl
  · simp only [bin, ite_true, BitVec.and_comm]
  · simp only [bin, Nat.reduceEqDiff, ite_false, ite_true, BitVec.or_comm]
lemma Zkv {z : Nat} {s : List Nat} (h : z ∈ s) : ZU z s = true :=
  List.any_eq_true.mpr ⟨z, h, Nat.beq_refl z⟩
lemma ZnZ (X : Sig) (U : Finset Sig) :
    (if decide (X ∈ U) then insert X (U.erase X) else U.erase X) = U := by
  by_cases h : X ∈ U
  · simp only [decide_eq_true h, ite_true, Finset.insert_erase h]
  · simp only [decide_eq_false h, Bool.false_eq_true, ite_false, Finset.erase_eq_of_notMem h]
lemma Zjt {z : Nat} {s : List Nat} (h : W z ∉ (s.map W).toFinset) : ZU z s = false := by
  cases hm1 : ZU z s
  · rfl
  · obtain ⟨w, hw, ew⟩ := List.any_eq_true.mp hm1
    exact absurd (List.mem_toFinset.mpr (List.mem_map_of_mem hw)) (by rw [Nat.eq_of_beq_eq_true ew]; exact h)
lemma ZkM {R : List Nat} {Tp T : Nat} {cuts : List Zah} {D : List Zm} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaX T Tp = true) (hcuts : ∀ x ∈ cuts, ZcI true R Tp x) (hD : Zg T D) (hH : ZhZ T CP = true)
    {e : Zm} {hs r : List Nat} (h : Zia T cuts D CH CP e hs = some r) : ZpQ T e := by
  classical
  obtain ⟨s, k, m⟩ := e
  unfold Zia at h
  cases hst : (asc s && !(ZU T s))
  · rw [hst] at h; cases h
  rw [hst] at h; simp only [Bool.cond_true] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hst
  obtain ⟨hasc, hTs⟩ := hst
  obtain ⟨snd, swnd⟩ := Zhn hasc
  have s64 := (Zjb hasc).2
  have allk := ZbO _ hs r h
  have memS : ∀ {A : Sig}, A ∈ (s.map W).toFinset → ∃ a ∈ s, W a = A := by
    intro A hA; exact List.mem_map.mp (List.mem_toFinset.mp hA)
  have kill : ∀ x ∈ Zcy s k m, (x.1.map W).Nodup → ∀ n, ¬ZI (W T) n x.2.1 x.2.2 (x.1.map W).toFinset :=
    fun x hx nd => ZnY hraw hcuts hD hH nd (allk x hx)
  have s64' : ∀ x ∈ s, x < 2 ^ 64 := s64
  intro n run
  cases n with
  | zero =>
    obtain ⟨eq, _⟩ := run
    have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [Zdp (s64 a ha) hT ea] at ha
    rw [Zkv ha] at hTs; exact Bool.noConfusion hTs
  | succ n =>
  rcases run with ⟨eq, _⟩ | ⟨U, A, B, d, hd, hk, hS, hA, hB, hAB, hf, tail⟩ | ⟨U, A, hm, hS, hA, hf, tail⟩
  · have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [Zdp (s64 a ha) hT ea] at ha
    rw [Zkv ha] at hTs; exact Bool.noConfusion hTs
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
        rw [ZfY]; rcases hcase with ⟨ex, ey⟩ | ⟨ex, ey⟩
        · rw [ex, ey]
        · rw [ex, ey, Znn hd]
      have hf' : W (nb d x y) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
      let rest := Zbg y (Zbg x s)
      let ka := decide (W x ∈ U)
      let kb := decide (W y ∈ U)
      let kid : List Nat × Nat × Nat := (nb d x y :: kept ka x (kept kb y rest), k - 1, m)
      have rest_map : rest.map W = ((s.map W).erase (W x)).erase (W y) := by
        have h1 := ZcL (s64 x hx) s s64'
        have h2 := ZcL (s64 y hy) (Zbg x s) (fun t ht => s64 t (Zjs _ _ t ht))
        rw [h1] at h2; exact h2
      have kmem : kid ∈ Zcy s k m := by
        unfold Zcy
        apply List.mem_append_left
        rw [Nat.blt_eq.mpr hk]; simp only [Bool.cond_true]
        refine List.mem_flatMap.mpr ⟨x, hx, List.mem_flatMap.mpr ⟨y, hy, ?_⟩⟩
        rw [Nat.blt_eq.mpr hxy]; simp only [Bool.cond_true]
        unfold Zkt
        refine List.mem_flatMap.mpr ⟨d, by have : d = 0 ∨ d = 1 := by omega
                                           rcases this with rfl | rfl <;> simp, ?_⟩
        have c1 : (Nat.beq (nb d x y) 0 || Nat.beq (nb d x y) full || ZU (nb d x y) s) = false := by
          simp only [Bool.or_eq_false_iff]
          exact ⟨⟨nbeq fun e => zp.1 (by rw [Zeq, e]; rfl), nbeq fun e => zp.2 (by rw [Zeq, e, ZmW])⟩, Zjt hf'⟩
        dsimp only; rw [c1]; simp only [Bool.cond_false]
        exact List.mem_flatMap.mpr ⟨ka, by cases ka <;> simp, List.mem_map.mpr ⟨kb, by cases kb <;> simp, rfl⟩⟩
      have kmap : kid.1.map W = W (nb d x y) :: kept ka (W x) (kept kb (W y) (((s.map W).erase (W x)).erase (W y))) := by
        simp only [kid, List.map_cons, ZcE, ← rest_map]
      have restS : (((s.map W).erase (W x)).erase (W y)).toFinset = (U.erase (W x)).erase (W y) := by
        rw [Zbq (swnd.erase _), Zbq swnd, Seq]
        ext j; simp only [Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
               fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
      have hxy' : W x ≠ W y := fun e => (Nat.ne_of_lt hxy) (Zdp (s64 x hx) (s64 y hy) e)
      have kfin : (kid.1.map W).toFinset = insert (bin d (W a) (W b)) U := by
        rw [kmap, List.toFinset_cons, ZaQ, ZaQ, restS, Zeq]
        congr 1
        exact ZaL (W x) (W y) U
      have rnd : (((s.map W).erase (W x)).erase (W y)).Nodup := (swnd.erase _).erase _
      have xr : W x ∉ ((s.map W).erase (W x)).erase (W y) := fun h => swnd.not_mem_erase (List.mem_of_mem_erase h)
      have yr : W y ∉ ((s.map W).erase (W x)).erase (W y) := (swnd.erase _).not_mem_erase
      have nd : (kid.1.map W).Nodup := by
        rw [kmap]
        refine List.nodup_cons.mpr ⟨?_, ZaF ka _ _ (ZaF kb _ _ rnd yr) ?_⟩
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
    have Zeq : neg (W a) = W (Nat.xor a full) := ZeD.symm
    have hf' : W (Nat.xor a full) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
    let rest := Zbg a s
    let ka := decide (W a ∈ U)
    let kid : List Nat × Nat × Nat := (Nat.xor a full :: kept ka a rest, k, m - 1)
    have rest_map : rest.map W = (s.map W).erase (W a) := ZcL (s64 a ha) s s64'
    have kmem : kid ∈ Zcy s k m := by
      unfold Zcy
      apply List.mem_append_right
      rw [Nat.blt_eq.mpr hm]; simp only [Bool.cond_true]
      refine List.mem_flatMap.mpr ⟨a, ha, ?_⟩
      unfold Zku
      dsimp only; rw [Zjt hf']; simp only [Bool.cond_false]
      exact List.mem_map.mpr ⟨ka, by cases ka <;> simp, rfl⟩
    have kmap : kid.1.map W = W (Nat.xor a full) :: kept ka (W a) ((s.map W).erase (W a)) := by
      simp only [kid, List.map_cons, ZcE, ← rest_map]
    have kfin : (kid.1.map W).toFinset = insert (neg (W a)) U := by
      rw [kmap, List.toFinset_cons, ZaQ, Zbq swnd, hS, Zeq]
      congr 1
      rw [Finset.erase_insert_eq_erase]
      exact ZnZ (W a) U
    have nd : (kid.1.map W).Nodup := by
      rw [kmap]
      refine List.nodup_cons.mpr ⟨?_, ZaF ka _ _ (swnd.erase _) swnd.not_mem_erase⟩
      intro hz
      apply hf'
      apply List.mem_toFinset.mpr
      rcases Zay hz with e | hz
      · rw [e]; exact List.mem_map_of_mem ha
      · exact List.mem_of_mem_erase hz
    exact kill kid kmem nd n (kfin ▸ tail)
lemma Zju {R : List Nat} {Tp T : Nat} {cuts : List Zah} {D : List Zm} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaX T Tp = true) (hcuts : ∀ x ∈ cuts, ZcI true R Tp x) (hD : Zg T D) (hH : ZhZ T CP = true) :
    ∀ (D' : List Zm) (hs : List Nat), Zeo T cuts D CH CP D' hs = true → Zg T D'
  | [], _, _ => ZeF T
  | e :: es, hs, h => by
    unfold Zeo at h
    cases hst : Zia T cuts D CH CP e hs with
    | none => rw [hst] at h; exact Bool.noConfusion h
    | some hs' =>
      rw [hst] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ZkM hT hraw hcuts hD hH hst
      · exact Zju hT hraw hcuts hD hH es hs' h x hx
lemma ZdV {l : List Sig} {i : Nat} {x : Sig} (h : l.getD i zero = x) (hx : x ≠ zero) : x ∈ l := by
  rw [List.getD_eq_getElem?_getD] at h
  cases e : l[i]? with
  | none => rw [e] at h; exact absurd h.symm hx
  | some y => rw [e] at h; simp only [Option.getD_some] at h; rw [← h]; exact List.mem_of_getElem? e
lemma ZkN (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper (gv w g)) (hn : gv w g ∉ w) :
    (ZL g = false ∧ ∃ d a b, d < 2 ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ gv w g = bin d a b) ∨
    (ZL g = true ∧ ∃ a ∈ w, proper a ∧ gv w g = neg a) := by
  cases hg : ZL g
  · left
    refine ⟨rfl, ?_⟩
    have e : w.map (nrm false) = w := by
      conv_rhs => rw [← List.map_id w]
      exact List.map_congr_left (fun a _ => ZbP a)
    have r := ZnR false w g h (fun _ => hg)
    rw [e] at r
    rcases r with r | ⟨_, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
    · unfold ZaK represented at r; rw [ZbP] at r
      exact absurd hp (r.resolve_left hn)
    · rw [ZbP] at eq
      exact ⟨d, a, b, by rcases hd with hd | ⟨hd, _⟩; exact hd; exact Bool.noConfusion hd, ha, hb, pa, pb, hab, eq⟩
  · right
    refine ⟨rfl, ?_⟩
    obtain ⟨o, l⟩ := g
    have ho : o = GateOp.not := by cases o <;> simp only [ZL] at hg <;> first | rfl | exact Bool.noConfusion hg
    subst ho
    cases l with
    | nil => exact absurd hp (by simp only [gv, List.map_nil, List.headD_nil]; exact fun h => h.2 (by decide))
    | cons i l =>
      have hv : gv w ⟨GateOp.not, i :: l⟩ = neg (w.getD i zero) := rfl
      rw [hv] at hp ⊢
      have pa := ZcD hp
      exact ⟨w.getD i zero, ZdV rfl pa.1, pa, rfl⟩
lemma Zoa {T : Sig} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper T) (hout : T ∈ execute gs w) :
    ∃ n S, ZI T n (gs.countP (fun g => !ZL g)) (gs.countP ZL) S ∧ ∀ a ∈ S, a ∈ w := by
  classical
  induction gs generalizing w with
  | nil => exact ⟨0, {T}, ZI.stop' 0 _ _ hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨n, S, run, sub⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha)) hout
    have c1 : (g :: gs).countP (fun g => !ZL g) = gs.countP (fun g => !ZL g) + (if ZL g then 0 else 1) := by
      rw [List.countP_cons]; try (cases ZL g <;> simp)
    have c2 : (g :: gs).countP ZL = gs.countP ZL + (if ZL g then 1 else 0) := by
      rw [List.countP_cons]; try (cases ZL g <;> simp)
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
      rcases ZkN w g (legal g (List.mem_cons_self ..)) zp hzw with ⟨hg, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩ | ⟨hg, a, ha, pa, eq⟩
      · rw [hg]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        refine ⟨n + 1, insert a (insert b (S.erase z)), ?_, ?_⟩
        · apply ZI.two' hd pa pb hab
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
        · apply ZI.one' pa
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
lemma ZjX {T p0 p1 p2 p3 : Nat} (hnm : ZkI T p0 p1 p2 p3 = true) (C : Circuit)
    (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) : 2 ≤ C.gates.countP ZL := by
  classical
  simp only [ZkI, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  have twoNots : 2 ≤ C.gates.countP ZL := by
    by_contra hlt2
    have hle1 : C.gates.countP ZL ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := Zni ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP ZL) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, ZL g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        ZaH C.gates (Zbf C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (ZbU p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP ZL = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := ZeB C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [ZL, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        ZaH pre (Zbf pre lgpre hpre) (x p0) (x p1) rfl (ZbU p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        ZaH pre (Zbf pre lgpre hpre) (x p1) (x p2) rfl (ZbU p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        ZaH pre (Zbf pre lgpre hpre) (x p2) (x p3) rfl (ZbU p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [ZbT, ZbT]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [ZbT, ZbT]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := Zbv g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := Zbv g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := ZeC l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply ZaH post (Zbf post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := Zbv g hgop hpre01 hv1
        have hstep01 := ZeC l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply ZaH post (Zbf post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  exact twoNots
lemma Zep {T Tp V Lf p0 p1 p2 p3 : Nat} {E}
    (hraw : ZaX T Tp = true) (hnm : ZkI T p0 p1 p2 p3 = true)
    (hB : Zu Tp [0, 1, 2, 3, 4, 5] E = true) (hf : ZJ true [0, 1, 2, 3, 4, 5] Tp Lf) (hV : V ≤ Lf + 3)
    (hroot : Zg T [([0, 1, 2, 3, 4, 5].map xN, V - 3, 2)])
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have two := ZjX hnm C legal correct
  have hsum := Zjo C.gates
  have b := ZbQ hB
  have hT64 : T < 2 ^ 64 := by simp only [ZaX, Bool.and_eq_true, Nat.blt_eq] at hraw; exact hraw.1
  have pT : proper (W T) := by
    rcases Zdr hraw with e | e
    · rw [e]; exact b.2.2.2.2.2
    · rw [e]; apply ZcD; rw [ZiX]; exact b.2.2.2.2.2
  have goalEq : (execute C.gates ZZ).getD C.output zero = W T := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (Zks C legal C.output r).trans ((correct (sample r)).trans (Zjm T r).symm)
  obtain ⟨n, S, run, sub⟩ := Zoa C.gates ZZ legal pT (ZdV goalEq pT.1)
  have eqS : S = ZZ.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha)
      have hd' : bit r (W T) ≠ bit s (W T) := by
        rcases Zdr hraw with e | e
        · rwa [e]
        · rw [e, Zak, Zak]; intro h'; exact hd (by simpa only [Bool.not_inj_iff] using h')
      obtain ⟨v, hv, hne⟩ := run.diff r s hd'
      by_cases veq : v = a
      · exact veq ▸ hv
      · exact absurd (iso v (sub v hv) veq) hne
  rw [eqS] at run
  by_cases m3 : 3 ≤ C.gates.countP ZL
  · have nc : ¬ZD (Zi id (observe (W T))) := Zbd pT
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract id nc (ZH.start (u := true) (roots := ZZ.map observe))
      (fun s hs => Or.inl (List.mem_map_of_mem (List.mem_toFinset.mp hs)))
    have := hf q nx r2 (Zhr hraw id hT)
    omega
  · have m2 : C.gates.countP ZL = 2 := by omega
    rw [m2] at run
    have run' := run.mono (k' := V - 3) (m' := 2) (by omega) (Nat.le_refl _)
    have e : (([0, 1, 2, 3, 4, 5].map xN).map W).toFinset = ZZ.toFinset := by
      simp only [ZZ, Zai, List.map_map]; rfl
    exact hroot _ (List.mem_singleton_self _) n (by rw [e]; exact run')
def w0 : Nat := 0xcccccccccccccccc
def w1 : Nat := 0xffff0000ffff0000
def w2 : Nat := 0xaaaaaaaaaaaaaaaa
def w3 : Nat := 0xff00ff00ff00ff00
def w4 : Nat := 0xffffffff00000000
def w5 : Nat := 0xf0f0f0f0f0f0f0f0
def w6 : Nat := 0xf000f000f000f000
def w7 : Nat := 0xffccffccffccffcc
def w8 : Nat := 0x33003300330033
def w9 : Nat := 0xffffccccffffcccc
def w10 : Nat := 0x5555555555555555
def w11 : Nat := 0xfcccfcccfcccfccc
def w12 : Nat := 0xfffff000fffff000
def w13 : Nat := 0xffccccccffcccccc
def w14 : Nat := 0xffcc0000ffcc0000
def w15 : Nat := 0xf0c0f0c0f0c0f0c0
def w16 : Nat := 0x333033303330333
def w17 : Nat := 0xffffaaaaffffaaaa
def w18 : Nat := 0xfcccf000fcccf000
def w19 : Nat := 0x33333300333333
def w20 : Nat := 0xffffff00ffffff00
def w21 : Nat := 0xeeeeeeeeeeeeeeee
def w22 : Nat := 0xff000000ff000000
def w23 : Nat := 0xaabbaabbaabbaabb
def w24 : Nat := 0xcccc0000cccc0000
def w25 : Nat := 0xfcccccccfccccccc
def w26 : Nat := 0xffccff00ffccff00
def w27 : Nat := 0xaa88aa88aa88aa88
def w28 : Nat := 0xc0c0c0c0c0c0c0c0
def w29 : Nat := 0xffffffffcccccccc
def w30 : Nat := 0xffffcccccccccccc
def w31 : Nat := 0xff00cc00ff00cc00
def w32 : Nat := 0xffffaaaa00000000
def w33 : Nat := 0xffff000000000000
def w34 : Nat := 0xfffff00000000000
def w35 : Nat := 0xabbbabbbabbbabbb
def w36 : Nat := 0xfccc0000fccc0000
def w37 : Nat := 0x3330fff03330fff
def w38 : Nat := 0xffffffffffff0000
def w39 : Nat := 0xfff0fff0fff0fff0
def w40 : Nat := 0xcc00cc00cc00cc00
def w41 : Nat := 0xccccc000ccccc000
def w42 : Nat := 0xf0f0f000f0f0f000
def w43 : Nat := 0xa0a0a0a0a0a0a0a0
def w44 : Nat := 0xffffffffaaaaaaaa
def w45 : Nat := 0xffccffcc00000000
def w46 : Nat := 0xffffff0000000000
def w47 : Nat := 0xffffffffff00ff00
def w48 : Nat := 0xf0000000f0000000
def w49 : Nat := 0xffccaa88ffccaa88
def w50 : Nat := 0xabbbafffabbbafff
def w51 : Nat := 0x5544554455445544
def w52 : Nat := 0xcc00cc00cc00cc
def w53 : Nat := 0xff00ff0000000000
def w54 : Nat := 0xffffffff00330033
def w55 : Nat := 0xfcfcfcfcfcfcfcfc
def w56 : Nat := 0x5577557755775577
def w57 : Nat := 0xfff00000fff00000
def w58 : Nat := 0x2222222222222222
def w59 : Nat := 0xa888a888a888a888
def w60 : Nat := 0x333333303333333
def w61 : Nat := 0xffaaffaaffaaffaa
def w62 : Nat := 0x1111111111111111
def w63 : Nat := 0xff000000ff0000
def w64 : Nat := 0x55555555
def w65 : Nat := 0x3300ff003300ff
def w66 : Nat := 0xfcccfccc00000000
def w67 : Nat := 0xf0c0f000f0c0f000
def w68 : Nat := 0xfaaafaaafaaafaaa
def w69 : Nat := 0xffffcccc00000000
def w70 : Nat := 0xffffff00ff00ff00
def w71 : Nat := 0xfafafafafafafafa
def w72 : Nat := 0xfffffffff000f000
def w73 : Nat := 0xcccccccc00000000
def w74 : Nat := 0xffff0000cccc0000
def w75 : Nat := 0xffffaaaaaaaaaaaa
def w76 : Nat := 0xffff0033ffff0033
def w77 : Nat := 0xffcccccc00000000
def w78 : Nat := 0xfccca888fccca888
def w79 : Nat := 0x55005500550055
def w80 : Nat := 0xee00ee00ee00ee00
def w81 : Nat := 0x33557700335577
def w82 : Nat := 0xffffffff03330333
def w83 : Nat := 0x5777577757775777
def w84 : Nat := 0xfcccf00000000000
def w85 : Nat := 0xaaaaa000aaaaa000
def w86 : Nat := 0xfffffcccfffffccc
def w87 : Nat := 0xaabbaabb00000000
def w88 : Nat := 0xf0c0f0c0f0c0f0c
def w89 : Nat := 0xfcfcccccfcfccccc
def w90 : Nat := 0x5550555055505550
def w91 : Nat := 0xcccccc00cccccc00
def w92 : Nat := 0xf000f00000000000
def w93 : Nat := 0x555055505550555
def w94 : Nat := 0xff00cc00cc00cc00
def w95 : Nat := 0xffffffccffccffcc
def w96 : Nat := 0x333300333333
def w97 : Nat := 0xfccccccc00000000
def w98 : Nat := 0xffffccccfccccccc
def w99 : Nat := 0xfffff000ccccc000
def w100 : Nat := 0x3030303030303030
def w101 : Nat := 0xf000f000f000f00
def w102 : Nat := 0xf0f00000f0f00000
def w103 : Nat := 0xffffc0c0ffffc0c0
def w104 : Nat := 0xeeee0000eeee0000
def w105 : Nat := 0xffaaaaaaffaaaaaa
def w106 : Nat := 0xffccffccff00ff00
def w107 : Nat := 0xffff0000ff000000
def w108 : Nat := 0xffffc000ffffc000
def w109 : Nat := 0xfffff0c0fffff0c0
def w110 : Nat := 0xffeeaaaaffeeaaaa
def w111 : Nat := 0xffffffffffcccccc
def w112 : Nat := 0x3300330033
def w113 : Nat := 0x33333300000000
def w114 : Nat := 0xffffffff00333333
def w115 : Nat := 0x55555fff55555fff
def w116 : Nat := 0xa888a000a888a000
def w117 : Nat := 0xf000c000c000c000
def w118 : Nat := 0x333303333333
def w119 : Nat := 0xefccefccefccefcc
def w120 : Nat := 0x5050505050505050
def w121 : Nat := 0x3300330033003300
def w122 : Nat := 0x3333000033330000
def w123 : Nat := 0xfffcfffcfffcfffc
def w124 : Nat := 0x3f3f00003f3f0000
def w125 : Nat := 0xffc0ffc0ffc0ffc0
def w126 : Nat := 0x3f3f3f003f3f3f00
def w127 : Nat := 0xffffcc00ffffcc00
def w128 : Nat := 0xffccffcccccccccc
def w129 : Nat := 0xffffccccffcccccc
def w130 : Nat := 0xffff003300330033
def w131 : Nat := 0xf0330033f0330033
def w132 : Nat := 0xabbbabbb00000000
def w133 : Nat := 0xffffffff03330fff
def w134 : Nat := 0xfff0ff00fff0ff00
def w135 : Nat := 0xf000f000f000f0
def w136 : Nat := 0xaa00aa00aa00aa
def w137 : Nat := 0x4c4c4c4c4c4c4c4c
def w138 : Nat := 0x8888888888888888
def w139 : Nat := 0x3f003f003f003f00
def w140 : Nat := 0xc000c000c000c000
def w141 : Nat := 0xffffffffff000000
def w142 : Nat := 0xccffccffccffccff
def w143 : Nat := 0xfcccfccccccccccc
def w144 : Nat := 0xffff0000f0000000
def w145 : Nat := 0xfffff000f000f000
def w146 : Nat := 0xffeeeeeeffeeeeee
def w147 : Nat := 0xfffffccccccccccc
def w148 : Nat := 0xabbbafff00000000
def w149 : Nat := 0xaa00aa00aa00aa00
def w150 : Nat := 0xfc00cc00fc00cc
def w151 : Nat := 0xffcf0000ffcf0000
def w152 : Nat := 0xfc00cc00fc00cc00
def w153 : Nat := 0xfffcffccfffcffcc
def w154 : Nat := 0x30003000300030
def w155 : Nat := 0x33000000330000
def w156 : Nat := 0xf0f00000f0f0000
def w157 : Nat := 0xaaffaaaaaaffaaaa
def w158 : Nat := 0xfffc0000fffc0000
def w159 : Nat := 0xccff0000ccff0000
def w160 : Nat := 0xec00ec00ec00ec
def w161 : Nat := 0xecececececececec
def w162 : Nat := 0x3333330033333300
def w163 : Nat := 0xff000000ff00
def w164 : Nat := 0xaaaaaa00aaaaaa00
def w165 : Nat := 0xf0f0f0f0f000f000
def w166 : Nat := 0xeeeeeeeeaaaaaaaa
def w167 : Nat := 0x555555ff555555ff
def w168 : Nat := 0xfaaa0000faaa0000
def w169 : Nat := 0xfffffffffcccfccc
def w170 : Nat := 0xfffff000ffff0000
def w171 : Nat := 0xfaeafaeafaeafaea
def w172 : Nat := 0xffcceeccffcceecc
def w173 : Nat := 0xffffccccff00cc00
def w174 : Nat := 0xffffffccff00ff00
def w175 : Nat := 0xaabbbbbbaabbbbbb
def w176 : Nat := 0x333033300000000
def w177 : Nat := 0xaabbaaffaabbaaff
def w178 : Nat := 0xfcccfcccfccc0000
def w179 : Nat := 0xffff0000fccc0000
def w180 : Nat := 0xfffffccc00000000
def w181 : Nat := 0xfffffcccfcccfccc
def w182 : Nat := 0xffffccccf000c000
def w183 : Nat := 0xffffffff55445544
def w184 : Nat := 0xffeeeeeeaaaaaaaa
def w185 : Nat := 0x33303330333
def w186 : Nat := 0xab00ab00ab00ab00
def w187 : Nat := 0x333577703335777
def w188 : Nat := 0xfffff03300330033
def w189 : Nat := 0xe0e0e0e0e0e0e0e
def w190 : Nat := 0x3232323232323232
def w191 : Nat := 0xa0a0a0a0a0a0a0a
def w192 : Nat := 0x300330003003300
def w193 : Nat := 0xf3f00000f3f0000
def w194 : Nat := 0x3330333033303330
def w195 : Nat := 0xfff00000fff0
def w196 : Nat := 0xaaa0aaa0aaa0aaa0
def w197 : Nat := 0xfafa0000fafa0000
def w198 : Nat := 0xff50ff50ff50ff50
def w199 : Nat := 0xdcdcdcdcdcdcdcdc
def w200 : Nat := 0xfafaaaaafafaaaaa
def w201 : Nat := 0xaabb0000aabb0000
def w202 : Nat := 0xfffcccccfffccccc
def w203 : Nat := 0xfcfc0000fcfc0000
def w204 : Nat := 0xff33ff00ff33ff00
def w205 : Nat := 0x5f4c5f4c5f4c5f4c
def w206 : Nat := 0xaa22aa22aa22aa22
def w207 : Nat := 0xff00c000ff00c0
def w208 : Nat := 0xc0c0ccc0c0c0ccc
def w209 : Nat := 0xffc0c0c0ffc0c0c0
def w210 : Nat := 0xcccc0000cccc
def w211 : Nat := 0xf0a0f0a0f0a0f0a0
def w212 : Nat := 0xff00aa00ff00aa00
def w213 : Nat := 0xff00ff00cc00cc00
def w214 : Nat := 0xff00ff00ff000000
def w215 : Nat := 0xffaa0000ffaa0000
def w216 : Nat := 0xffffccccffff0000
def w217 : Nat := 0xffffff00ffff0000
def w218 : Nat := 0x55555500555555
def w219 : Nat := 0xaa88aa00aa88aa00
def w220 : Nat := 0xfcccfcccf000f000
def w221 : Nat := 0xfeeefeeefeeefeee
def w222 : Nat := 0xffcc0000cccc0000
def w223 : Nat := 0xffccccccff000000
def w224 : Nat := 0xffffcc00cc00cc00
def w225 : Nat := 0x11555500115555
def w226 : Nat := 0x33113300331133
def w227 : Nat := 0x333000003330000
def w228 : Nat := 0xffff0333ffff0333
def w229 : Nat := 0x515051505150515
def w230 : Nat := 0xfaeafaaafaeafaaa
def w231 : Nat := 0x330000003300
def w232 : Nat := 0xaabbbbbb00000000
def w233 : Nat := 0x333333300000000
def w234 : Nat := 0x57775fff57775fff
def w235 : Nat := 0xffffccff00330033
def w236 : Nat := 0xab00af00ab00af00

def Zem : Nat := 7378697629483820646
def Zjv : List Nat := [0,1]
def Zwc : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
lemma ZX : Zu Zem Zjv Zwc = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zwd : List Zx := []
lemma ZqQ : ∀ p ∈ Zwd, Za true Zjv Zem p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZBK : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZkO : ZC := (ZBK.map (ZE true Zwd),[],[[]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzK : Zz true Zjv Zem ZkO := Zw (Zs ZqQ (by decide +kernel)) (by decide +kernel)
def ZzL : List Nat := [2,4]
def ZzM : List Nat := [1,8]
def Zwe := Zd ZkO.cuts
def Zwf := Zd (ZkO.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwg : Zy true Zjv Zem Zwc ZkO 0 0 3 2 2 4 5 15 ZzL ZzM Zwe Zwf := Zt ZX ZzK (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBL : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zjw : List (List Nat) := [[w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwh : Zo true Zem 2 Zjw := Zf (nl := 0) (nx := []) (Zb ZBL 0 []) Zwg (Zn true Zem 1) rfl rfl (by decide +kernel)
def ZDo := Zd Zjw
set_option maxRecDepth 16384 in
lemma ZDp : 1 = Zjw.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zaa : ZJ true Zjv Zem 3 := Zp ZX Zwh (by decide +kernel)

def Zbh : Nat := 1591483802437686806
def Zdh : List Nat := [0,1,2]
def Zwi : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
lemma Zcv : Zu Zbh Zdh Zwi = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zwj : Za true Zdh Zbh (51,3,[0,2],false) := Ze (w := 0) Zcv ZX Zaa (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zwk : Za true Zdh Zbh (15,3,[0,1],false) := Ze (w := 0) Zcv ZX Zaa (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zwl : Za true Zdh Zbh (85,3,[1,2],false) := Ze (w := 0) Zcv ZX Zaa (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zob : List Zx := [(51,3,[0,2],false),(15,3,[0,1],false),(85,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqR : ∀ p ∈ Zob, Za true Zdh Zbh p := by
  intro p hp
  simp only [Zob, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Zwj
  · exact Zwk
  · exact Zwl
set_option maxRecDepth 16384 in
def ZBM : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
def ZkP : ZC := (ZBM.map (ZE true Zob),[],[[]],[1,2,4],[0,3,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzN : Zz true Zdh Zbh ZkP := Zw (Zs ZqR (by decide +kernel)) (by decide +kernel)
def ZzO : List Nat := [2,4,16]
def ZzP : List Nat := [1,8,32,64,128]
def Zwm := Zd ZkP.cuts
def Zwn := Zd (ZkP.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZeG : Zy true Zdh Zbh Zwi ZkP 3 3 31 3 5 32 1057 32767 ZzO ZzP Zwm Zwn := Zt Zcv ZzN (by decide +kernel)
set_option maxRecDepth 16384 in
def ZkQ : List (List Nat) := [[1,2,0,3,5,4,6,7,8,9]]
set_option maxRecDepth 16384 in
def Zjx : List (List Nat) := [[w21,w71,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwo : Zo true Zbh 2 Zjx := Zf (nl := 0) (nx := []) (Zb ZkQ 3 [512]) ZeG (Zn true Zbh 1) rfl rfl (by decide +kernel)
def Zwp := Zd Zjx
set_option maxRecDepth 16384 in
lemma Zwq : 1 = Zjx.length := rfl
set_option maxRecDepth 16384 in
def Zjy : List (List Nat) := [[w2,w0,w5,0xfefefefefefefefe],[w2,w0,w71,w55],[w2,w21,w5,w55],[w0,w21,w5,w71],[w189,w2,w0,w5],[w190,w2,w0,w5],[0x5454545454545454,w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwr : Zo true Zbh 3 Zjy := Zf (nl := 1) (nx := Zwp) (Zb ZkQ 12 [0x2300132213]) ZeG Zwo Zwq rfl (by decide +kernel)
def Zws := Zd Zjy
set_option maxRecDepth 16384 in
lemma Zwt : 7 = Zjy.length := rfl
set_option maxRecDepth 16384 in
def Zjz : List (List Nat) := [[w2,w0,w21,w5],[w2,w0,w5,w71],[w2,w0,w5,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwu : Zo true Zbh 4 Zjz := Zf (nl := 7) (nx := Zws) (Zb ZkQ 39 [0x730240e160e21e1,0x4118232050e02e16,0x21e01e29131052]) ZeG Zwr Zwt rfl (by decide +kernel)
def Zwv := Zd Zjz
set_option maxRecDepth 16384 in
lemma Zww : 3 = Zjz.length := rfl
set_option maxRecDepth 16384 in
def ZjA : List (List Nat) := [[w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwx : Zo true Zbh 5 ZjA := Zf (nl := 3) (nx := Zwv) (Zb ZkQ 12 [0x24001502132]) ZeG Zwu Zww rfl (by decide +kernel)
def ZDq := Zd ZjA
set_option maxRecDepth 16384 in
lemma ZDr : 1 = ZjA.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjB : ZJ true Zdh Zbh 6 := Zp Zcv Zwx (by decide +kernel)

def Zdi : Nat := 88947449870942524
def Zgg : List Nat := [0,1,2,3]
def Zwy : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
lemma Zgh : Zu Zdi Zgg Zwy = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zwz : Za true Zgg Zdi (21845,6,[1,2,3],false) := Ze (w := 0) Zgh Zcv ZjB (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zoc : List Zx := [(21845,6,[1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqS : ∀ p ∈ Zoc, Za true Zgg Zdi p := by
  intro p hp
  simp only [Zoc, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zwz
set_option maxRecDepth 16384 in
def ZBN : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZkR : ZC := (ZBN.map (ZE true Zoc),[],[[]],[2,3,4,5,8],[0,1,6,7,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzQ : Zz true Zgg Zdi ZkR := Zw (Zs ZqS (by decide +kernel)) (by decide +kernel)
def ZzR : List Nat := [4,8,16,32,256]
def ZzS : List Nat := [1,2,64,128,512,1024,2048,4096,8192,16384,32768]
def ZwA := Zd ZkR.cuts
def ZwB := Zd (ZkR.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwC : Zy true Zgg Zdi Zwy ZkR 1 1 2047 5 11 2048 17600780175361 36028797018963967 ZzR ZzS ZwA ZwB := Zt Zgh ZzQ (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBO : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZjC : List (List Nat) := [[w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwD : Zo true Zdi 6 ZjC := Zf (nl := 0) (nx := []) (Zb ZBO 2 [53216]) ZwC (Zn true Zdi 5) rfl rfl (by decide +kernel)
def ZDs := Zd ZjC
set_option maxRecDepth 16384 in
lemma ZDt : 1 = ZjC.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zod : ZJ true Zgg Zdi 7 := Zp Zgh ZwD (by decide +kernel)

def Zdj : Nat := 161006143437275708
def Zgi : List Nat := [0,1,2,3]
def ZwE : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
lemma ZjD : Zu Zdj Zgi ZwE = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZwF : Za true Zgi Zdj (43690,6,[1,2,3],false) := Ze (w := 1) ZjD Zcv ZjB (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zoe : List Zx := [(43690,6,[1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqT : ∀ p ∈ Zoe, Za true Zgi Zdj p := by
  intro p hp
  simp only [Zoe, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZwF
set_option maxRecDepth 16384 in
def ZBP : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZkS : ZC := (ZBP.map (ZE true Zoe),[],[[]],[2,3,4,5,9],[0,1,6,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzT : Zz true Zgi Zdj ZkS := Zw (Zs ZqT (by decide +kernel)) (by decide +kernel)
def ZzU : List Nat := [4,8,16,32,512]
def ZzV : List Nat := [1,2,64,128,256,1024,2048,4096,8192,16384,32768]
def ZwG := Zd ZkS.cuts
def ZwH := Zd (ZkS.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwI : Zy true Zgi Zdj ZwE ZkS 1 1 2047 5 11 2048 17600780175361 36028797018963967 ZzU ZzV ZwG ZwH := Zt ZjD ZzT (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBQ : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZjE : List (List Nat) := [[w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwJ : Zo true Zdj 6 ZjE := Zf (nl := 0) (nx := []) (Zb ZBQ 2 [53216]) ZwI (Zn true Zdj 5) rfl rfl (by decide +kernel)
def ZDu := Zd ZjE
set_option maxRecDepth 16384 in
lemma ZDv : 1 = ZjE.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwK : ZJ true Zgi Zdj 7 := Zp ZjD ZwJ (by decide +kernel)

def Zdk : Nat := 13599952493558414524
def Zgj : List Nat := [0,1,2]
def ZwL : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
lemma ZkT : Zu Zdk Zgj ZwL = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZwM : Za true Zgj Zdk (85,3,[1,2],false) := Ze (w := 0) ZkT ZX Zaa (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zof : List Zx := [(85,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqU : ∀ p ∈ Zof, Za true Zgj Zdk p := by
  intro p hp
  simp only [Zof, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZwM
set_option maxRecDepth 16384 in
def ZBR : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZkU : ZC := (ZBR.map (ZE true Zof),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzW : Zz true Zgj Zdk ZkU := Zw (Zs ZqU (by decide +kernel)) (by decide +kernel)
def ZzX : List Nat := [4,8,16,32,128]
def ZzY : List Nat := [1,2,64]
def ZwN := Zd ZkU.cuts
def ZwO := Zd (ZkU.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwP : Zy true Zgj Zdk ZwL ZkU 1 1 7 5 3 8 4681 32767 ZzX ZzY ZwN ZwO := Zt ZkT ZzW (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBS : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZjF : List (List Nat) := [[w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwQ : Zo true Zdk 3 ZjF := Zf (nl := 0) (nx := []) (Zb ZBS 2 [480]) ZwP (Zn true Zdk 2) rfl rfl (by decide +kernel)
def ZDw := Zd ZjF
set_option maxRecDepth 16384 in
lemma ZDx : 1 = ZjF.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBT : ZJ true Zgj Zdk 4 := Zp ZkT ZwQ (by decide +kernel)

def Zen : Nat := 12442509728149187756
def ZjG : List Nat := [0,1,2]
def ZwR : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
lemma Zbw : Zu Zen ZjG ZwR = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZwS : List Zx := []
lemma ZqV : ∀ p ∈ ZwS, Za true ZjG Zen p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZBU : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZkV : ZC := (ZBU.map (ZE true ZwS),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzZ : Zz true ZjG Zen ZkV := Zw (Zs ZqV (by decide +kernel)) (by decide +kernel)
def ZAa : List Nat := [4,8,32,128]
def ZAb : List Nat := [1,2,16,64]
def ZwT := Zd ZkV.cuts
def ZwU := Zd (ZkV.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwV : Zy true ZjG Zen ZwR ZkV 0 0 15 4 4 16 4369 65535 ZAa ZAb ZwT ZwU := Zt Zbw ZzZ (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBV : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZjH : List (List Nat) := [[w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwW : Zo true Zen 2 ZjH := Zf (nl := 0) (nx := []) (Zb ZBV 0 []) ZwV (Zn true Zen 1) rfl rfl (by decide +kernel)
def ZDy := Zd ZjH
set_option maxRecDepth 16384 in
lemma ZDz : 1 = ZjH.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zcw : ZJ true ZjG Zen 3 := Zp Zbw ZwW (by decide +kernel)

def Zbx : Nat := 1934888513964743386
def ZcM : List Nat := [0,1,2,3]
def ZwX : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
lemma Zdl : Zu Zbx ZcM ZwX = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZwY : Za true ZcM Zbx (255,4,[1,0,2],false) := Ze (w := 0) Zdl ZkT ZBT (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZwZ : Za true ZcM Zbx (51,3,[0,2],false) := Ze (w := 0) Zdl ZX Zaa (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zxa : Za true ZcM Zbx (61680,3,[3,0,1],true) := Ze (w := 4) Zdl Zbw Zcw (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zxb : Za true ZcM Zbx (13056,3,[0,2],false) := Ze (w := 8) Zdl ZX Zaa (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zog : List Zx := [(255,4,[1,0,2],false),(51,3,[0,2],false),(61680,3,[3,0,1],true),(13056,3,[0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqW : ∀ p ∈ Zog, Za true ZcM Zbx p := by
  intro p hp
  simp only [Zog, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ZwY
  · exact ZwZ
  · exact Zxa
  · exact Zxb
set_option maxRecDepth 16384 in
def ZBW : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2)]),(1,[]),(2,[]),(3,[])]
set_option maxRecDepth 16384 in
def ZkW : ZC := (ZBW.map (ZE true Zog),[],[[]],[1,3,4,6,7,9,11,12],[0,2,5,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAc : Zz true ZcM Zbx ZkW := Zw (Zs ZqW (by decide +kernel)) (by decide +kernel)
def ZAd : List Nat := [2,8,16,64,128,512,2048,4096]
def ZAe : List Nat := [1,4,32,256,1024,8192,16384,32768]
def Zxc := Zd ZkW.cuts
def Zxd := Zd (ZkW.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zno : Zy true ZcM Zbx ZwX ZkW 4 4 255 8 8 256 72340172838076673 18446744073709551615 ZAd ZAe Zxc Zxd := Zt Zdl ZAc (by decide +kernel)
set_option maxRecDepth 16384 in
def Zxe : List (List Nat) := [[1,3,2,0,6,5,4]]
set_option maxRecDepth 16384 in
def ZjI : List (List Nat) := [[w100,w2,w5,w3],[w120,w2,w0,w5,w3],[w43,w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxf : Zo true Zbx 4 ZjI := Zf (nl := 0) (nx := []) (Zb Zxe 5 [0x2330e1]) Zno (Zn true Zbx 3) rfl rfl (by decide +kernel)
def Zxg := Zd ZjI
set_option maxRecDepth 16384 in
lemma Zxh : 3 = ZjI.length := rfl
set_option maxRecDepth 16384 in
def ZjJ : List (List Nat) := [[w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxi : Zo true Zbx 5 ZjJ := Zf (nl := 3) (nx := Zxg) (Zb Zxe 13 [0x117e066e052241e0]) Zno Zxf Zxh rfl (by decide +kernel)
def ZDA := Zd ZjJ
set_option maxRecDepth 16384 in
lemma ZDB : 1 = ZjJ.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxj : ZJ true ZcM Zbx 6 := Zp Zdl Zxi (by decide +kernel)

def Zdm : Nat := 1880844493789993498
def Zgk : List Nat := [0,1,2]
def Zxk : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
lemma ZjK : Zu Zdm Zgk Zxk = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zxl : Za true Zgk Zdm (51,3,[0,2],false) := Ze (w := 0) ZjK ZX Zaa (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zoh : List Zx := [(51,3,[0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqX : ∀ p ∈ Zoh, Za true Zgk Zdm p := by
  intro p hp
  simp only [Zoh, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zxl
set_option maxRecDepth 16384 in
def ZBX : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZkX : ZC := (ZBX.map (ZE true Zoh),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAf : Zz true Zgk Zdm ZkX := Zw (Zs ZqX (by decide +kernel)) (by decide +kernel)
def ZAg : List Nat := [2,8,16]
def ZAh : List Nat := [1,4,32,64,128]
def Zxm := Zd ZkX.cuts
def Zxn := Zd (ZkX.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxo : Zy true Zgk Zdm Zxk ZkX 1 1 31 3 5 32 1057 32767 ZAg ZAh Zxm Zxn := Zt ZjK ZAf (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBY : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZjL : List (List Nat) := [[w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxp : Zo true Zdm 3 ZjL := Zf (nl := 0) (nx := []) (Zb ZBY 2 [480]) Zxo (Zn true Zdm 2) rfl rfl (by decide +kernel)
def ZDC := Zd ZjL
set_option maxRecDepth 16384 in
lemma ZDD : 1 = ZjL.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxq : ZJ true Zgk Zdm 4 := Zp ZjK Zxp (by decide +kernel)

def Zdn : Nat := 3182967604875373612
def Zgl : List Nat := [0,1,2]
def Zxr : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
lemma ZaC : Zu Zdn Zgl Zxr = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zxs : Za true Zgl Zdn (170,3,[1,2],false) := Ze (w := 1) ZaC ZX Zaa (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zoi : List Zx := [(170,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqY : ∀ p ∈ Zoi, Za true Zgl Zdn p := by
  intro p hp
  simp only [Zoi, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zxs
set_option maxRecDepth 16384 in
def ZBZ : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZkY : ZC := (ZBZ.map (ZE true Zoi),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAi : Zz true Zgl Zdn ZkY := Zw (Zs ZqY (by decide +kernel)) (by decide +kernel)
def ZAj : List Nat := [4,8,32]
def ZAk : List Nat := [1,2,16,64,128]
def Zxt := Zd ZkY.cuts
def Zxu := Zd (ZkY.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxv : Zy true Zgl Zdn Zxr ZkY 1 1 31 3 5 32 1057 32767 ZAj ZAk Zxt Zxu := Zt ZaC ZAi (by decide +kernel)
set_option maxRecDepth 16384 in
def ZCa : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZjM : List (List Nat) := [[w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxw : Zo true Zdn 3 ZjM := Zf (nl := 0) (nx := []) (Zb ZCa 2 [480]) Zxv (Zn true Zdn 2) rfl rfl (by decide +kernel)
def ZDE := Zd ZjM
set_option maxRecDepth 16384 in
lemma ZDF : 1 = ZjM.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZaY : ZJ true Zgl Zdn 4 := Zp ZaC Zxw (by decide +kernel)

def ZaM : Nat := 1932073721247308496
def Zby : List Nat := [0,1,2,3]
def Zxx : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
lemma Zbz : Zu ZaM Zby Zxx = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zxy : Za true Zby ZaM (65280,4,[0,1,2],false) := Ze (w := 8) Zbz ZjK Zxq (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zxz : Za true Zby ZaM (13107,4,[3,2,0],false) := Ze (w := 0) Zbz ZaC ZaY (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZxA : Za true Zby ZaM (43690,4,[1,3,2],false) := Ze (w := 1) Zbz ZaC ZaY (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZxB : Za true Zby ZaM (52428,4,[0,2,3],false) := Ze (w := 2) Zbz ZaC ZaY (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZxC : Za true Zby ZaM (61680,3,[3,0,1],true) := Ze (w := 4) Zbz Zbw Zcw (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZxD : Za true Zby ZaM (34952,3,[2,3],false) := Ze (w := 3) Zbz ZX Zaa (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZxE : Za true Zby ZaM (13056,3,[0,2],false) := Ze (w := 8) Zbz ZX Zaa (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zoj : List Zx := [(65280,4,[0,1,2],false),(13107,4,[3,2,0],false),(43690,4,[1,3,2],false),(52428,4,[0,2,3],false),(61680,3,[3,0,1],true),(34952,3,[2,3],false),(13056,3,[0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqZ : ∀ p ∈ Zoj, Za true Zby ZaM p := by
  intro p hp
  simp only [Zoj, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Zxy
  · exact Zxz
  · exact ZxA
  · exact ZxB
  · exact ZxC
  · exact ZxD
  · exact ZxE
set_option maxRecDepth 16384 in
def ZCb : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(1,[]),(2,[]),(0,[]),(3,[]),(4,[]),(5,[]),(6,[])]
set_option maxRecDepth 16384 in
def ZkZ : ZC := (ZCb.map (ZE true Zoj),[],[[]],[4,6,7,9,11,12],[0,1,2,3,5,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAl : Zz true Zby ZaM ZkZ := Zw (Zs ZqZ (by decide +kernel)) (by decide +kernel)
def ZAm : List Nat := [16,64,128,512,2048,4096]
def ZAn : List Nat := [1,2,4,8,32,256,1024,8192,16384,32768]
def ZxF := Zd ZkZ.cuts
def ZxG := Zd (ZkZ.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjN : Zy true Zby ZaM Zxx ZkZ 8 8 1023 6 10 1024 1127000493261825 1152921504606846975 ZAm ZAn ZxF ZxG := Zt Zbz ZAl (by decide +kernel)
set_option maxRecDepth 16384 in
def Zok : List (List Nat) := [[7,6,5,2,4,1,0,8,9,10,11,12,14,13,17,16],[15,3]]
set_option maxRecDepth 16384 in
def ZjO : List (List Nat) := [[0xa000a000a000a000,w2,w0,w5,w3],[w100,w2,w6,w5,w3],[w43,w149,w0,w5,w3],[w43,w2,w28,w5,w3],[w149,w2,w0,w6,w5],[0xaaa0aaa0aaa0aaa,w2,w0,w5,w3],[0x50f050f050f050f0,w2,w0,w5,w3],[0x5f005f005f005f00,w2,w0,w5,w3],[0xa0aaa0aaa0aaa0aa,w2,w0,w5,w3],[w2,w0,w5,0xf500f500f500f500,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxH : Zo true ZaM 4 ZjO := Zf (nl := 0) (nx := []) (Zb Zok 6 [0x453654]) ZjN (Zn true ZaM 3) rfl rfl (by decide +kernel)
def ZxI := Zd ZjO
set_option maxRecDepth 16384 in
lemma ZxJ : 10 = ZjO.length := rfl
set_option maxRecDepth 16384 in
def ZjP : List (List Nat) := [[w191,w2,w0,w5,w3],[w101,w2,w0,w5,w3],[w100,w2,w5,w3],[w43,w2,w0,w5,w3],[w149,w2,w0,w5,w3],[w2,w28,w5,w3],[w2,w0,w6,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxK : Zo true ZaM 5 ZjP := Zf (nl := 10) (nx := ZxI) (Zb Zok 109 [0x113b660e25523e12,0xe4224b330e23322,0x3e400e20020022e0,0x6673e10e2008be15,0x1e10e01a3932335b,0x60e391e11b2270e0,0x122a3e56b0b0e103,0xe00b32b375e043e0,0x2000e20083]) ZjN ZxH ZxJ rfl (by decide +kernel)
def ZxL := Zd ZjP
set_option maxRecDepth 16384 in
lemma ZxM : 7 = ZjP.length := rfl
set_option maxRecDepth 16384 in
def ZjQ : List (List Nat) := [[w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxN : Zo true ZaM 6 ZjQ := Zf (nl := 7) (nx := ZxL) (Zb Zok 22 [0x42b53000b373a1e1,0x8001b1e0945]) ZjN ZxK ZxM rfl (by decide +kernel)
def ZDG := Zd ZjQ
set_option maxRecDepth 16384 in
lemma ZDH : 1 = ZjQ.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zol : ZJ true Zby ZaM 7 := Zp Zbz ZxN (by decide +kernel)

def ZbV : Nat := 263464598351905704
def Zds : List Nat := [0,1,2,3]
def ZpR : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
lemma Zib : Zu ZbV Zds ZpR = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zra : Za true Zds ZbV (3855,4,[0,3,1],false) := Ze (w := 0) Zib ZaC ZaY (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zla : List Zx := [(3855,4,[0,3,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zom : ∀ p ∈ Zla, Za true Zds ZbV p := by
  intro p hp
  simp only [Zla, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zra
set_option maxRecDepth 16384 in
def ZAo : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zic : ZC := (ZAo.map (ZE true Zla),[],[[]],[3,5,7,8,9],[0,1,2,4,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxO : Zz true Zds ZbV Zic := Zw (Zs Zom (by decide +kernel)) (by decide +kernel)
def ZxP : List Nat := [8,32,128,256,512]
def ZxQ : List Nat := [1,2,4,16,64,1024,2048,4096,8192,16384,32768]
def Zrb := Zd Zic.cuts
def Zrc := Zd (Zic.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrd : Zy true Zds ZbV ZpR Zic 1 1 2047 5 11 2048 17600780175361 36028797018963967 ZxP ZxQ Zrb Zrc := Zt Zib ZxO (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAp : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zgm : List (List Nat) := [[w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zre : Zo true ZbV 4 Zgm := Zf (nl := 0) (nx := []) (Zb ZAp 2 [1248]) Zrd (Zn true ZbV 3) rfl rfl (by decide +kernel)
def ZCc := Zd Zgm
set_option maxRecDepth 16384 in
lemma ZCd : 1 = Zgm.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAq : ZJ true Zds ZbV 5 := Zp Zib Zre (by decide +kernel)

def ZbW : Nat := 434041037028460038
def Zdt : List Nat := [0,1,2]
def ZpS : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
lemma ZeH : Zu ZbW Zdt ZpS = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zrf : Za true Zdt ZbW (15,3,[0,1],false) := Ze (w := 0) ZeH ZX Zaa (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlb : List Zx := [(15,3,[0,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zon : ∀ p ∈ Zlb, Za true Zdt ZbW p := by
  intro p hp
  simp only [Zlb, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zrf
set_option maxRecDepth 16384 in
def ZAr : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zid : ZC := (ZAr.map (ZE true Zlb),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxR : Zz true Zdt ZbW Zid := Zw (Zs Zon (by decide +kernel)) (by decide +kernel)
def ZxS : List Nat := [2,4]
def ZxT : List Nat := [1,8,16,32,64,128]
def Zrg := Zd Zid.cuts
def Zrh := Zd (Zid.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zri : Zy true Zdt ZbW ZpS Zid 1 1 63 2 6 64 65 4095 ZxS ZxT Zrg Zrh := Zt ZeH ZxR (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAs : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zgn : List (List Nat) := [[w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrj : Zo true ZbW 3 Zgn := Zf (nl := 0) (nx := []) (Zb ZAs 2 [480]) Zri (Zn true ZbW 2) rfl rfl (by decide +kernel)
def ZCe := Zd Zgn
set_option maxRecDepth 16384 in
lemma ZCf : 1 = Zgn.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpT : ZJ true Zdt ZbW 4 := Zp ZeH Zrj (by decide +kernel)

def ZbX : Nat := 2170205185142300190
def Zdu : List Nat := [0,1,2]
def ZpU : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
lemma Zdv : Zu ZbX Zdu ZpU = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zrk : Za true Zdu ZbX (51,3,[0,2],false) := Ze (w := 0) Zdv ZX Zaa (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlc : List Zx := [(51,3,[0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zoo : ∀ p ∈ Zlc, Za true Zdu ZbX p := by
  intro p hp
  simp only [Zlc, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zrk
set_option maxRecDepth 16384 in
def ZAt : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zie : ZC := (ZAt.map (ZE true Zlc),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxU : Zz true Zdu ZbX Zie := Zw (Zs Zoo (by decide +kernel)) (by decide +kernel)
def ZxV : List Nat := [2,4,8,16]
def ZxW : List Nat := [1,32,64,128]
def Zrl := Zd Zie.cuts
def Zrm := Zd (Zie.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrn : Zy true Zdu ZbX ZpU Zie 1 1 15 4 4 16 4369 65535 ZxV ZxW Zrl Zrm := Zt Zdv ZxU (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAu : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zgo : List (List Nat) := [[w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zro : Zo true ZbX 3 Zgo := Zf (nl := 0) (nx := []) (Zb ZAu 2 [736]) Zrn (Zn true ZbX 2) rfl rfl (by decide +kernel)
def ZCg := Zd Zgo
set_option maxRecDepth 16384 in
lemma ZCh : 1 = Zgo.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zld : ZJ true Zdu ZbX 4 := Zp Zdv Zro (by decide +kernel)

def ZbY : Nat := 7668058320836127338
def Zdw : List Nat := [0,1,2]
def ZpV : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
lemma ZcN : Zu ZbY Zdw ZpV = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zrp : Za true Zdw ZbY (240,3,[0,1],false) := Ze (w := 4) ZcN ZX Zaa (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zle : List Zx := [(240,3,[0,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zop : ∀ p ∈ Zle, Za true Zdw ZbY p := by
  intro p hp
  simp only [Zle, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zrp
set_option maxRecDepth 16384 in
def ZAv : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zif : ZC := (ZAv.map (ZE true Zle),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxX : Zz true Zdw ZbY Zif := Zw (Zs Zop (by decide +kernel)) (by decide +kernel)
def ZxY : List Nat := [2,8,32,64]
def ZxZ : List Nat := [1,4,16,128]
def Zrq := Zd Zif.cuts
def Zrr := Zd (Zif.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrs : Zy true Zdw ZbY ZpV Zif 1 1 15 4 4 16 4369 65535 ZxY ZxZ Zrq Zrr := Zt ZcN ZxX (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAw : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zgp : List (List Nat) := [[w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrt : Zo true ZbY 3 Zgp := Zf (nl := 0) (nx := []) (Zb ZAw 2 [736]) Zrs (Zn true ZbY 2) rfl rfl (by decide +kernel)
def ZCi := Zd Zgp
set_option maxRecDepth 16384 in
lemma ZCj : 1 = Zgp.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zig : ZJ true Zdw ZbY 4 := Zp ZcN Zrt (by decide +kernel)

def Zbk : Nat := 502721979333871354
def ZbZ : List Nat := [0,1,2,3]
def ZpW : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
lemma Zca : Zu Zbk ZbZ ZpW = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zru : Za true ZbZ Zbk (65280,4,[0,1,2],false) := Ze (w := 8) Zca ZeH ZpT (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zrv : Za true ZbZ Zbk (52428,4,[0,2,3],false) := Ze (w := 2) Zca Zdv Zld (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zrw : Za true ZbZ Zbk (3855,4,[0,1,3],false) := Ze (w := 0) Zca ZcN Zig (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlf : List Zx := [(65280,4,[0,1,2],false),(52428,4,[0,2,3],false),(3855,4,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zoq : ∀ p ∈ Zlf, Za true ZbZ Zbk p := by
  intro p hp
  simp only [Zlf, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Zru
  · exact Zrv
  · exact Zrw
set_option maxRecDepth 16384 in
def ZAx : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
def Zih : ZC := (ZAx.map (ZE true Zlf),[],[[]],[1,3,4,5,6,7,9,10],[0,2,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zya : Zz true ZbZ Zbk Zih := Zw (Zs Zoq (by decide +kernel)) (by decide +kernel)
def Zyb : List Nat := [2,8,16,32,64,128,512,1024]
def Zyc : List Nat := [1,4,256,2048,4096,8192,16384,32768]
def Zrx := Zd Zih.cuts
def Zry := Zd (Zih.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrz : Zy true ZbZ Zbk ZpW Zih 3 3 255 8 8 256 72340172838076673 18446744073709551615 Zyb Zyc Zrx Zry := Zt Zca Zya (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAy : List (List Nat) := [[0,2,1]]
set_option maxRecDepth 16384 in
def Zgq : List (List Nat) := [[w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrA : Zo true Zbk 5 Zgq := Zf (nl := 0) (nx := []) (Zb ZAy 10 [0x7e03e11e03e11e2]) Zrz (Zn true Zbk 4) rfl rfl (by decide +kernel)
def ZCk := Zd Zgq
set_option maxRecDepth 16384 in
lemma ZCl : 1 = Zgq.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zlg : ZJ true ZbZ Zbk 6 := Zp Zca ZrA (by decide +kernel)

def Zbl : Nat := 3238137542137097456
def Zcb : List Nat := [0,1,2,3]
def ZpX : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
lemma ZcO : Zu Zbl Zcb ZpX = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZrB : Za true Zcb Zbl (65280,4,[0,1,2],false) := Ze (w := 8) ZcO ZaC ZaY (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrC : Za true Zcb Zbl (43690,4,[2,1,3],false) := Ze (w := 1) ZcO ZcN Zig (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrD : Za true Zcb Zbl (17476,3,[2,3],false) := Ze (w := 2) ZcO ZX Zaa (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlh : List Zx := [(65280,4,[0,1,2],false),(43690,4,[2,1,3],false),(17476,3,[2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zor : ∀ p ∈ Zlh, Za true Zcb Zbl p := by
  intro p hp
  simp only [Zlh, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ZrB
  · exact ZrC
  · exact ZrD
set_option maxRecDepth 16384 in
def ZAz : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
def Zii : ZC := (ZAz.map (ZE true Zlh),[],[[]],[4,5,6,7,10,11,13],[0,1,2,3,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyd : Zz true Zcb Zbl Zii := Zw (Zs Zor (by decide +kernel)) (by decide +kernel)
def Zye : List Nat := [16,32,64,128,1024,2048,8192]
def Zyf : List Nat := [1,2,4,8,256,512,4096,16384,32768]
def ZrE := Zd Zii.cuts
def ZrF := Zd (Zii.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrG : Zy true Zcb Zbl ZpX Zii 3 3 511 7 9 512 18049651735527937 9223372036854775807 Zye Zyf ZrE ZrF := Zt ZcO Zyd (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAA : List (List Nat) := [[2,0,1]]
set_option maxRecDepth 16384 in
def Zgr : List (List Nat) := [[w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrH : Zo true Zbl 5 Zgr := Zf (nl := 0) (nx := []) (Zb ZAA 10 [0x6e12e02e1228e0]) ZrG (Zn true Zbl 4) rfl rfl (by decide +kernel)
def ZCm := Zd Zgr
set_option maxRecDepth 16384 in
lemma ZCn : 1 = Zgr.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpY : ZJ true Zcb Zbl 6 := Zp ZcO ZrH (by decide +kernel)

def Zcc : Nat := 12320910682756000508
def Zdx : List Nat := [0,1,2,3]
def ZpZ : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
lemma ZeI : Zu Zcc Zdx ZpZ = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZrI : Za true Zdx Zcc (3855,3,[0,1,3],false) := Ze (w := 0) ZeI Zbw Zcw (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zli : List Zx := [(3855,3,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zos : ∀ p ∈ Zli, Za true Zdx Zcc p := by
  intro p hp
  simp only [Zli, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZrI
set_option maxRecDepth 16384 in
def ZAB : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zij : ZC := (ZAB.map (ZE true Zli),[],[[]],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyg : Zz true Zdx Zcc Zij := Zw (Zs Zos (by decide +kernel)) (by decide +kernel)
def Zyh : List Nat := [4,8,16,32,64,128,512,2048,8192,32768]
def Zyi : List Nat := [1,2,256,1024,4096,16384]
def ZrJ := Zd Zij.cuts
def ZrK := Zd (Zij.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrL : Zy true Zdx Zcc ZpZ Zij 1 1 63 10 6 64 18300341342965825 1152921504606846975 Zyh Zyi ZrJ ZrK := Zt ZeI Zyg (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAC : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zgs : List (List Nat) := [[w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrM : Zo true Zcc 3 Zgs := Zf (nl := 0) (nx := []) (Zb ZAC 1 [0]) ZrL (Zn true Zcc 2) rfl rfl (by decide +kernel)
def ZCo := Zd Zgs
set_option maxRecDepth 16384 in
lemma ZCp : 1 = Zgs.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqa : ZJ true Zdx Zcc 4 := Zp ZeI ZrM (by decide +kernel)

def ZM : Nat := 89134710445091724
def ZQ : List Nat := [0,1,2,3,4]
def Zqb : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
lemma ZS : Zu ZM ZQ Zqb = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZrN : Za true ZQ ZM (4294901760,7,[0,1,2,3],false) := Ze (w := 16) ZS Zgh Zod (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrO : Za true ZQ ZM (1431655765,7,[4,1,3,2],false) := Ze (w := 0) ZS ZjD ZwK (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrP : Za true ZQ ZM (252645135,6,[1,0,3,4],false) := Ze (w := 0) ZS Zdl Zxj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrQ : Za true ZQ ZM (858993459,7,[2,0,3,4],false) := Ze (w := 0) ZS Zbz Zol (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrR : Za true ZQ ZM (4042322160,5,[0,1,3,4],false) := Ze (w := 4) ZS Zib ZAq (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrS : Za true ZQ ZM (2863311530,6,[1,2,3,4],false) := Ze (w := 1) ZS Zca Zlg (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrT : Za true ZQ ZM (16711935,6,[0,4,1,2],false) := Ze (w := 0) ZS ZcO ZpY (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrU : Za true ZQ ZM (15728880,4,[0,4,1],false) := Ze (w := 4) ZS ZaC ZaY (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrV : Za true ZQ ZM (2694881440,4,[1,3,4],false) := Ze (w := 5) ZS Zdv Zld (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrW : Za true ZQ ZM (10485920,3,[1,4],false) := Ze (w := 5) ZS ZX Zaa (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zot : Za true ZQ ZM (11141120,3,[1,2],false) := Ze (w := 17) ZS ZX Zaa (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zou : Za true ZQ ZM (1285,3,[1,3],false) := Ze (w := 0) ZS ZX Zaa (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zov : Za true ZQ ZM (808464432,4,[0,4,3],false) := Ze (w := 4) ZS ZaC ZaY (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zow : Za true ZQ ZM (286331153,4,[4,3,2],false) := Ze (w := 0) ZS ZaC ZaY (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zox : Za true ZQ ZM (1431633920,6,[1,2,3],false) := Ze (w := 16) ZS Zcv ZjB (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zoy : Za true ZQ ZM (4278255360,4,[4,1,2,0],true) := Ze (w := 8) ZS ZeI Zqa (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zoz : Za true ZQ ZM (572662306,4,[2,3,4],false) := Ze (w := 1) ZS ZaC ZaY (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZoA : Za true ZQ ZM (538976288,3,[3,4],false) := Ze (w := 5) ZS ZX Zaa (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZoB : Za true ZQ ZM (251662080,3,[4,1,0],true) := Ze (w := 8) ZS Zbw Zcw (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZoC : Za true ZQ ZM (5570645,4,[4,1,2],false) := Ze (w := 0) ZS ZaC ZaY (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZoD : Za true ZQ ZM (84213760,3,[1,3],false) := Ze (w := 16) ZS ZX Zaa (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZoE : Za true ZQ ZM (286326784,3,[2,3],false) := Ze (w := 16) ZS ZX Zaa (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZoF : Za true ZQ ZM (5570560,3,[1,2],false) := Ze (w := 16) ZS ZX Zaa (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZoG : Za true ZQ ZM (855651072,3,[4,2,0],true) := Ze (w := 8) ZS Zbw Zcw (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlj : List Zx := [(4294901760,7,[0,1,2,3],false),(1431655765,7,[4,1,3,2],false),(252645135,6,[1,0,3,4],false),(858993459,7,[2,0,3,4],false),(4042322160,5,[0,1,3,4],false),(2863311530,6,[1,2,3,4],false),(16711935,6,[0,4,1,2],false),(15728880,4,[0,4,1],false),(2694881440,4,[1,3,4],false),(10485920,3,[1,4],false),(11141120,3,[1,2],false),(1285,3,[1,3],false),(808464432,4,[0,4,3],false),(286331153,4,[4,3,2],false),(1431633920,6,[1,2,3],false),(4278255360,4,[4,1,2,0],true),(572662306,4,[2,3,4],false),(538976288,3,[3,4],false),(251662080,3,[4,1,0],true),(5570645,4,[4,1,2],false),(84213760,3,[1,3],false),(286326784,3,[2,3],false),(5570560,3,[1,2],false),(855651072,3,[4,2,0],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoH : ∀ p ∈ Zlj, Za true ZQ ZM p := by
  intro p hp
  simp only [Zlj, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ZrN
  · exact ZrO
  · exact ZrP
  · exact ZrQ
  · exact ZrR
  · exact ZrS
  · exact ZrT
  · exact ZrU
  · exact ZrV
  · exact ZrW
  · exact Zot
  · exact Zou
  · exact Zov
  · exact Zow
  · exact Zox
  · exact Zoy
  · exact Zoz
  · exact ZoA
  · exact ZoB
  · exact ZoC
  · exact ZoD
  · exact ZoE
  · exact ZoF
  · exact ZoG
set_option maxRecDepth 16384 in
def ZAD : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[(1,1,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(1,[]),(2,[]),(3,[]),(1,[(1,2,3)]),(4,[]),(5,[]),(3,[(1,0,2)]),(1,[(1,2,3),(0,0,4)]),(3,[(1,0,2),(0,3,4)]),(2,[(0,2,3)]),(6,[]),(1,[(1,1,2)]),(5,[(1,0,2)]),(7,[]),(8,[(1,0,1)]),(9,[]),(10,[]),(11,[]),(0,[(1,0,1),(3,2,4)]),(12,[]),(13,[]),(14,[]),(15,[]),(1,[(0,0,3),(1,1,2)]),(16,[]),(1,[(1,1,3),(1,1,2)]),(17,[]),(18,[]),(19,[]),(1,[(1,1,3)]),(1,[(1,1,2),(1,2,3),(1,1,3)]),(0,[(1,1,2),(1,2,3),(1,1,3)]),(0,[(1,1,2),(1,1,3),(0,2,5)]),(0,[(1,1,2),(1,1,3)]),(0,[(2,2,3),(1,1,2)]),(3,[(2,0,2)]),(0,[(1,1,2),(3,3,4)]),(3,[(0,0,3)]),(0,[(1,2,3),(3,1,4)]),(3,[(3,2,3)]),(20,[]),(3,[(3,1,2)]),(3,[(0,1,2)]),(21,[]),(1,[(1,1,2),(1,2,3)]),(1,[(1,1,2),(1,3,4)]),(14,[(1,0,2)]),(3,[(3,1,2),(0,2,3)]),(0,[(1,2,3),(1,1,3)]),(3,[(0,0,2)]),(0,[(1,1,2),(1,3,4)]),(0,[(1,1,3),(3,2,4)]),(1,[(1,1,2),(0,0,3),(1,1,5)]),(1,[(1,1,2),(0,0,3),(1,2,5)]),(1,[(0,0,3),(1,1,2),(1,4,5)]),(3,[(0,2,3)]),(2,[(3,0,2)]),(22,[]),(23,[]),(2,[(3,1,2)]),(1,[(0,0,3),(1,1,4)]),(1,[(0,0,3),(1,1,4),(3,2,5)]),(1,[(0,0,3),(1,2,4)]),(1,[(0,0,3),(1,2,4),(3,1,5)])]
set_option maxRecDepth 16384 in
def Zik : ZC := (ZAD.map (ZE true Zlj),[],[[]],[2,3,7,8,9,11,13,15,18,19,20,21,24],[0,1,4,5,6,10,12,14,16,17,22,23,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyj : Zz true ZQ ZM Zik := Zw (Zs ZoH (by decide +kernel)) (by decide +kernel)
def Zyk : List Nat := [4,8,128,256,512,2048,8192,32768,262144,524288,1048576,2097152,16777216]
def Zyl : List Nat := [1,2,16,32,64,1024,4096,16384,65536,131072,4194304,8388608,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def ZrX := Zd Zik.cuts
def ZrY := Zd (Zik.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZbK : Zy true ZQ ZM Zqb Zik 72 72 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) Zyk Zyl ZrX ZrY := Zt ZS Zyj (by decide +kernel)
set_option maxRecDepth 16384 in
def Zdy : List (List Nat) := [[23,34,24,25,27,35,29,9,21,13,54,18,48,10,5,51],[19,14,8,36,47,43,45,28,0,66,11,63,49,22,32,30],[20,64,2,57,58,15,72,16,50,12,65,46,17,73,75,74],[59,76,33,79,78,77,81,44,80,83,82,52,31,56,41,37],[86,87,88,89,84,85,1,3,91,94,98,99,90,92,93,96],[95,97,100,101,38,53,116,112,108,117,114,110,103,106,105,102],[109,111,113,115,104,107,6,7,4,62,39,61,60,69,71,138],[42,129,130,128,121,131,141,134,142,127,125,124,122,140,68,132],[133,118,119,120,126,136,135,137,139,123,55,40,26,67,70,144],[161,145,146,147,148,160,162,143,159,151,158,152,153,149,150,156],[155,157,154]]
set_option maxRecDepth 16384 in
def Zgt : List (List Nat) := [[0x3fc33cc03fc33cc,w2,w0,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrZ : Zo true ZM 4 Zgt := Zf (nl := 0) (nx := []) (Zb Zdy 0 []) ZbK (Zn true ZM 3) rfl rfl (by decide +kernel)
def Zsa := Zd Zgt
set_option maxRecDepth 16384 in
lemma Zsb : 1 = Zgt.length := rfl
set_option maxRecDepth 16384 in
def Zgu : List (List Nat) := [[w27,w55,w7,w39,w1],[w2,w55,w14,w7,w39,w1],[w150,w192,w2,w0,w5,w1],[w88,w2,w0,w3,w151,w1],[0xf3c0f3c0f3c0f3c,w2,w0,w3,w1],[w193,w51,w0,w5,w3,w1],[w51,w0,w5,w3,w151,w1],[0x5574557455745574,w0,w5,w3,w1],[w2,w0,w5,w152,w153,w1],[w2,w5,w152,w89,w7,w1],[0xcffcc000cffcc,w2,w0,w5,w3,w57],[w0,w5,0xf5f45544f5f45544,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsc : Zo true ZM 5 Zgu := Zf (nl := 1) (nx := Zsa) (Zb Zdy 22 [0x1e2c0e51e2c0e91f,0x24bcbc32c2c331e5,188430]) ZbK ZrZ Zsb rfl (by decide +kernel)
def Zsd := Zd Zgu
set_option maxRecDepth 16384 in
lemma Zse : 12 = Zgu.length := rfl
set_option maxRecDepth 16384 in
def Zgv : List (List Nat) := [[w2,w0,w5,w3,w57],[w194,w2,w5,w3,w7,w1],[w2,w0,w5,w3,0xffdcffdcffdcffdc,w1],[w2,w0,w5,w3,w153,w1],[w2,w55,w7,w39,w1],[w195,w90,w0,w5,w3],[w154,w88,w2,w0,w3,w1],[w154,w51,w0,w5,w3,w1],[w155,w51,w0,w5,w3,w1],[w101,w27,w0,w5,w7,w1],[w101,w2,w0,w5,w14,w7,w1],[w88,w27,w0,w5,w3,w1],[w88,w2,w0,w102,w3,w1],[w88,w2,w0,w5,w3,w14,w1],[w156,w2,w0,w15,w3,w7,w1],[w121,w2,w0,w5,w134,w1],[w122,w90,w0,w5,w3,w1],[w120,w2,w0,w3,w57],[w51,w0,w15,w5,w3,w1],[w51,w0,w102,w5,w3,w1],[w51,w0,w5,w3,w14,w7,w1],[w51,w0,w5,w3,w14,w1],[w90,w0,w5,w3,w7,w1],[w90,w0,w5,w3,w57],[w90,w0,w5,w3,w57,w1],[w27,w0,w5,w3,w123,w1],[w27,w0,w5,w7,w39,w1],[w27,w5,w55,w3,w7,w1],[w196,w0,w5,w3,w57],[w2,w0,w15,w3,w123,w1],[w2,w0,w15,w7,w39,w1],[w2,w0,w5,w197,w3,w7],[w2,w0,w5,w3,w14,w123,w1],[w2,w0,w5,w3,w7,w57],[w2,w0,w5,w3,w7,w57,w1],[w2,w0,w5,w3,w57,w134],[w2,w0,w5,w198,w7,w1],[w2,w0,w5,w14,w7,w39,w1],[w2,w0,w5,w7,w134,w1],[w2,w0,w71,w3,w57],[w2,w199,w5,w3,w7,w1],[w2,w15,w55,w3,w7,w1],[w2,w5,w89,w3,w7,w1],[w2,w5,w55,w3,w14,w7,w1],[w157,w0,w5,w3,w7,w1],[w0,w5,w200,w3,w7,w1],[w150,w2,w0,w5,w89,w3,w1],[w150,w2,w0,w5,w3,w1],[w192,w2,w0,w5,w89,w3,w1],[0xf0cffcc0f0cffcc,w2,w0,w5,w3,w1],[w193,w2,w0,w5,w3,w7,w1],[0x3330330033303300,w2,w0,w5,w3,w1],[w51,w201,w0,w5,w3,w7],[w51,w0,w5,w3,w7,0xffff5544ffff5544],[0x5554555455545554,w0,w5,w3,w7,w1],[w2,w201,w0,w5,w3,w7],[w2,0xaf8caf8caf8caf8c,w0,w5,w3,w1],[w2,w0,0xf0c0ffccf0c0ffcc,w5,w3,w7,w1],[w2,w0,w5,0xf3f03300f3f03300,w3,w1],[w2,w0,w5,0xfac8fac8fac8fac8,w3,w7,w1],[w2,w0,w5,w152,w89,w3,w1],[w2,w0,w5,w89,w3,w153,w1],[w2,w0,w5,w3,w7,w151,w1],[w2,w0,w5,w3,w7,w158],[w2,w0,w5,w3,w7,w158,w1],[w2,w0,w5,w3,w57,w202],[w2,w0,w5,w3,w158],[w2,w0,w5,w3,w202,w1],[w2,w0,w5,w3,0xfffcff00fffcff00,w1],[0xaabaaabaaabaaaba,w0,w5,w3,w7,w1],[0xaabbaaaaaabbaaaa,w0,w5,w3,w7,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsf : Zo true ZM 6 Zgv := Zf (nl := 12) (nx := Zsd) (Zb Zdy 711 [0x3b7e1d9ecc00feac,0xc0e27e55e6b2e21d,0xc4c3531e23c9e034,0xc0e50de2fe2f2524,0x2c1e9cecec2e50e9,0xb00fe80bde2cbc4e,0xe85f2ff2f2d882e6,0xe56d559e00afe23,0x22e5008d053d50e4,0xe24e5220ea3e09d2,0x2e32e00e8b54e10,0xe03221e03e13325,0x15001e51e0550e15,0x31e500e5224e01e,0x881e43e2ebeb1e50,0x2fe22e10e22e33e2,0x51e13e500fe05e31,0x9e1ed52202e5ad22,0x8e250ea0e01e24e5,0x4c4c3e2550505f4f,0xe247e02e4cbcb7e2,0xe004fe1ae011fe13,0xe01e18d00ea1f02f,0x2e12e00f06600330,0xcbcb4e52e100e1bc,0xbc2e00e7d4c4c0e3,0x1331e58b8b2e03e5,0xe06d551e45e014fe,0x1e00b541e53e0330,0xe21e02e10f2e27e5,0x231b2342e26e841,0x54e4353e08e1354e,0xb5305032233fd530,0x6e03eeb5e0322334,0xe04e14c4c1e22e1b,0xf4c4c1e232d32248,0x2b2b8e541e803f03,0xfe34c4c0e20f4c4c,0xe12e7d1e200fe403,0x500e52242e015e03,0x52205f555e82b2b5,0x5bd5333e513f13f5,0x2d30e30f2e52230e,0xe217e08e10e4b1e2,0x51e26e1357e04e11,0xeebcbcb9934d5505,0xeb23f23f0ecd3e51,0x3322553354d055eb,0x1b1b2201e5d6e522,0x4e6c0eeb9931b3ad,0x4c33f33f0e0dcccc,0x7e02e13e2aa2e24c,0x2e22e122aa3e02e1,0xe45b5bbe210e23e0,0xe15e22ea6e247e02,0x5e204fe035217e02,0xde26c6c555e2001b,0xd534bd43440e235b,0x4b405dd46c6c130d,0xe00e51b1b23d39d3,0x534e4353e07e1350,0x9c339c9c2030339c,0xeeb2524e38e139c,0x2e9c7e31e012fe1,0xc4c23e04e459c9c0,0x23e80e4c4e30d0d4,0x4e217e09e15b5b0e,0x1e217e04e14ea]) ZbK Zsc Zse rfl (by decide +kernel)
def Zsg := Zd Zgv
set_option maxRecDepth 16384 in
lemma Zsh : 71 = Zgv.length := rfl
set_option maxRecDepth 16384 in
def Zgw : List (List Nat) := [[0xf0000000f0000,w2,w0,w5,w3,w1],[w155,w2,w0,w5,w3,w1],[0x303000003030000,w2,w0,w5,w3,w1],[w2,w0,w5,w3,w123,w1],[w135,w2,w0,w5,w3,w7,w1],[w135,w2,w0,w71,w3,w1],[w135,w2,w0,w55,w3,w1],[w63,w2,w0,w5,w55,w3,w1],[w63,w2,w0,w5,w3,w7,w1],[w63,w2,w0,w5,w3,w39,w1],[w101,w122,w2,w0,w5,w3,w1],[w101,w2,w0,w5,w7,w1],[w156,w2,w0,w5,w3,w7,w1],[w100,w2,w0,w3,w39,w1],[w121,w2,w0,w102,w5,w3,w1],[w121,w2,w0,w5,w39,w1],[w122,w2,w0,w5,w3,w39,w1],[w120,w2,w0,w5,w3,w7,w1],[w120,w2,w0,w3,w39,w1],[w2,w0,w102,w5,w22,w3],[w2,w0,w102,w5,w3,w7,w1],[w2,w0,w5,w71,w3,w7,w1],[w2,w0,w5,w3,w61,w7,w1],[w2,w0,w5,w3,w7,w39,w1],[w2,w0,w5,w3,w39,w1],[w2,w0,w5,w7,w39,w1],[w2,w0,w71,w3,w39,w1],[w2,w0,w55,w3,w39,w1],[w2,w21,w5,w3,w7,w1],[w2,w5,w55,w3,w7,w1],[w195,w2,w0,w5,w3,w39],[w154,w2,w0,w5,w3,w7,w1],[w155,w2,w0,w5,w3,w7,w1],[0xee00ee00ee00ee,w2,w0,w5,w3,w1],[0xfa00fa00fa00fa,w2,w0,w5,w3,w1],[0xfc00fc00fc00fc,w2,w0,w5,w3,w1],[w63,w157,w0,w5,w3,w1],[w189,w2,w0,w5,w3,w1],[0xf0a0f0a0f0a0f0a,w2,w0,w5,w3,w1],[w88,w2,w0,w5,w3,w7,w1],[w88,w2,w0,w5,w3,w1],[0xfff00000fff0000,w2,w0,w5,w3,w1],[w190,w2,w0,w5,w3,w1],[0x3322332233223322,w2,w0,w5,w3,w1],[w194,w2,w0,w5,w3,w1],[w51,w2,w0,w5,w3,w7,w1],[w51,w0,w5,w3,w7,w1],[w51,w0,w5,w3,w1],[w90,w0,w5,w3,w39,w1],[w90,w0,w5,w3,w1],[w27,w0,w5,w3,w7,w1],[w196,w0,w5,w3,w39,w1],[w2,0xaaff0000aaff0000,w0,w5,w3],[w2,w0,0xccfcccfcccfcccfc,w5,w3,w1],[w2,w0,w159,w5,w3,w1],[w2,w0,0xccffccccccffcccc,w5,w3,w1],[w2,w0,0xcfcccfcccfcccfcc,w5,w3,w1],[w2,w0,0xcfcf0000cfcf0000,w5,w3,w1],[w2,w0,0xcfcfcccccfcfcccc,w5,w3,w1],[w2,w0,w199,w5,w3,w1],[w2,w0,0xddccddccddccddcc,w5,w3,w1],[w2,w0,w15,w5,w3,w7,w1],[w2,w0,w5,0xf0ff0000f0ff0000,w3,w1],[w2,w0,w5,0xf0fff0f0f0fff0f0,w3,w1],[w2,w0,w5,0xf3f0f3f0f3f0f3f0,w3,w1],[w2,w0,w5,0xf3f3f0f0f3f3f0f0,w3,w1],[w2,w0,w5,0xf5f0f5f0f5f0f5f0,w3,w1],[w2,w0,w5,w197,w3],[w2,w0,w5,w11,w3,w1],[w2,w0,w5,w203,w55,w3,w1],[w2,w0,w5,w203,w3,w1],[w2,w0,w5,w89,w3,w1],[w2,w0,w5,w3,0xff0f0000ff0f0000,w1],[w2,w0,w5,w3,0xff0fff00ff0fff00,w1],[w2,w0,w5,w3,0xff30ff30ff30ff30,w1],[w2,w0,w5,w3,w204,w1],[w2,w0,w5,w3,w198,w1],[w2,w0,w5,w3,w14,w7,w1],[w2,w0,w5,w3,w14,w1],[w2,w0,w5,w3,w13,w1],[w2,w0,w5,w3,w7,0xffeeffeeffeeffee,w1],[w2,w0,w5,w3,w7,w123,w1],[w2,w0,w5,w3,w57],[w2,w0,w5,w3,w57,w39],[w2,w0,w5,w3,w57,w39,w1],[w2,w0,w5,w3,w57,w1],[w2,w0,w5,w3,0xfff0f0f0fff0f0f0,w1],[w2,w0,w5,w3,w134,w1],[w2,w5,w11,w3,w1],[w157,w0,w5,w3,w1],[w0,w5,w200,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsi : Zo true ZM 7 Zgw := Zf (nl := 71) (nx := Zsg) (Zb Zdy 1947 [0xc30e0ae462e092e0,0x3ea92e31e214fe1b,0xe9b07fe34b7e30e2,0x403fe34e0ee19e35,0xfe194e07b01fe0de,0x44661e443f35e00d,0xe41e01eab00551e0,0x6e0353e02253eab4,0x22343e0355e01eab,0x706fe2309fe2ee03,0x53f43e8770cfe08e,0xb40f332e0be8353f,0xdbdb2022e85e31e9,0xdb3e35e81e5887e3,0xb22551eab1f0e2db,0x4e23ea1e4b5e51e9,0x50e21e9b001e22ea,0xfb222e02e233528e,0x3b2e1b3e20e03eeb,0x38e55eeb1e29e33e,0x43e31e24b4b5e22e,0xe24e10e22e38e24e,0xde1bdce18cee4332,0x54e08e1522fdbe42,0x17ea551b63f1e01b,0xe4b5e0350f3e04e,0xe319fe12e78e11ea,0xe852e02e4331b1b0,0x8e23e6c1e873f6c1,0xe6cbbbb22ebb4efc,0xe0886c6c7e860f21,0x2e306fe415fe0443,0xb432e41e325522e4,0x30e3b8e170f47e34,0x2e3c1e3b3e30e20e,0x2d1f2e02b0e3cc1f,0xf51e24d4c1e20b0e,0x4e12e5b1e06e283,0xbe11e20e14e512e,0x5e002fe12efb03fe,0x32e014fe32e280f2,0x51ea02fe04e3bc3e,0xbbbbaad0f59eae1f,0xe20ebb001ebbf1f5,0x553550b0e502f553,0x3551e493f553553d,0xc333e50e7c90f1e5,0x2e41e22e5b6e02e7,0xe23e844e81e41e5c,0xf2e234c1e5c3a3f4,0xe8b1e20e47c0e212,0xe8b1e3c1e8b4e1b,0x6e08e25e5b0e2be5,0xe0e0f1e05b4e0fb5,0xb2d43e6b1e03e41,0x5050e06e4752e40e,0x2f552233554e6b0e,0x6fefb07c7c0032f2,0xe706fe6b1e3b9ec0,0xc3bec2e3b776eec3,0xfe1f0fae15e3bb,0xae442fbe403e6b6d,0x520f20f52f443e6b,0xe8ee44e205fe03e4,0x12e262f2ee81efb6,0xb6e000fe46d00cfe,0x2e5bae5c01fe01e6,0x2e5b4e5c0b2e08e2,0x1fce05e22b04fe0,0x1fe872f3e86dce0,0xf82f1e848e80b0b,0xe0bc000fe3b530f3,0x58e004fe4ad4e06e,0xe50e05b5b55b3f25,0x535300c3f2251e41,0xe50e00eab008d505,0x531b1b3449d0e531,0x4b3e50e21ead3f25,0xe9b55aadd56ea51e,0xfecb1ea336e50e20,0xe0becb07fe26e001,0xbfe3ae833228e39,0x3e8aeab6e09e37e2,0xe85eab06fe01ecd3,0x6e32233220e31e6b,0x8e005fe21e304fe2,0xfee90e30e25e88e4,0xe89e41e80e43e015,0x10e30e25e004fe11,0xe83e420e4ee00ffe,0xe057c7c03558c8c0,0xe842e81e46e0ed50,0x55d5da0f0e459d54,0xe1300e5d5e004fe1,0x28e35e090f0e010f,0x21e30afe27e1b332,0x3448e38e9226e3ae,0xe17e39e40ffe3443,0xb08fe10e27e8b02f,0x6b02fe11e29e11e8,0xe11e0d30e46c6c0e,0x2eb0d0d0ce42d08f,0x24ea6e08b8b0e12e,0xb6e01e1c20e1e3f2,0x17e02e13ea0e20e5,0x5b0e23e121e1c1e2,0xe01104f22f3f221e,0x1001e1c1e24e1c0,0x225008d50011f510,0x51e231f21f1e21e1,0xf1e09e1c00fe9dd,0xcfe16ee00e20022d,0x21e051f41f03fe00,0x424e0f2e4de900ad,0x2882225f1e870f22,0xdc2e4b1c1cde5b0e,0x51edc1e8b6edc01f,0x3561f535bd55f0f5,0xee09ea0ecb1eaed5,0x71f303fe00cfe19,0x2321be61e900661e,0xfe04e0b2e10e22e3,0x38e07eab3e05e707,0x7b0e296e2de01e1b,0xe28e301fe9b01fe3,0xe238e22e9b0e31ff,0xce4016fe10cfe200,0x3e0b340e20e42e0b,0x31b1b27fe11e21e4,0x7e1b18fe100fe1b3,0xe103fe1b441b1b44,0x6e10e35e3cc1f13f,0xe30e20e3c20e3c4d,0x900fe11e23e70e10,0xe0bce12be15b5bae,0x1e25e1310e20e12,0x11f505535325b250,0xc72f02e8c0b58c8c,0x3e42b2b2e50e02e8,0x1f1e542f5514f225,0x1b1b34450f553558,0xe201fe360e29ae23,0xfe1be202fe36e231,0x41e018fe10afe221,0xe13e01e2300fe05e,0x4fe18e33e05e324f,0xfe008fe4fbfb6e90,0x43e69e93e01e2300,0xe82e32412f23222e,0x333e03320e8c0e21,0x8c5e0b8e77e23322,0x32e0b6e71e30e20e,0xe20e31e2335e0b1e,0x6e400ee140f32e00,0xe302e3ae0dbdb1e3,0xfebb01fe37b0e39a,0xdb3e80e324fee301,0x313113311335e11e,0xbb6e71edb34f34f1,0x7e74edb5ebbf1fbb,0xf74f64f3d54f044f,0x1e1b13fe09edb084,0x1b13fe03ae008fe3,0x6e1b4e005fe1b01e,0xe40e3050e331fe1,0xe4b32e51efe4b442,0xe908fe29e4b6e302,0x3c3c4d3e2d1f3e02,0x1f9ea6e204fe07e2,0x2e0c21e0c82f31f2,0xf30505fd52f0c0c2,0xe4b0e7c55a0f392,0xe7c0e4c0e7c4c4c,0x3fe300fe0c0cfe35,0xfea1e30ea1e30ea0,0x1e03e0c0e00c0c08,0xea003300331e03ea,0xc1e24e5b5ea3e0b7,0x21ecbbe53e8b2e11,0xe05b4e061f50e05e,0xe52d440e02e494f1,0xf30abab005e481f1,0xb4fa4f559c9c92,0x80f0062f3e107c7c,0xf40432f1e42e31e0,0x30a2f2e30e0334c4,0xe451f4e071f03fe0,0x9e30e3b02fe008f,0xe205fe003fe141f,0x210fe30e03b3b3e0,0x2e344d4f0e32422f,0x2e30e3b06fe31e3b,0xb7e01ffe11e31e3b,0xe0305e3bc6e39e3,0xf0e233003efc0e72,0x2febeb1e71e3b35,0xb453d54eb60febeb,0xb8803fe71e3be4fe,0x2e34e3bbc3a2f4e3,0xb1e32e0b4e76e232,0xfe90e2332231e0,0xe61e01e601b1f2e1,0x95e75e601e1f6e15,123518]) ZbK Zsf Zsh rfl (by decide +kernel)
def Zsj := Zd Zgw
set_option maxRecDepth 16384 in
lemma Zsk : 91 = Zgw.length := rfl
set_option maxRecDepth 16384 in
def Zgx : List (List Nat) := [[w135,w2,w0,w5,w3,w1],[w63,w2,w0,w5,w3,w1],[w101,w2,w0,w5,w3,w1],[w156,w2,w0,w5,w3,w1],[w100,w2,w0,w5,w3,w1],[w121,w2,w0,w5,w3,w1],[w122,w2,w0,w5,w3,w1],[w120,w2,w0,w5,w3,w1],[0x5500550055005500,w2,w0,w5,w3,w1],[w2,w0,w21,w5,w3,w1],[w2,w0,w6,w5,w3,w1],[w2,w0,w102,w5,w3,w1],[w2,w0,w5,w71,w3,w1],[w2,w0,w5,w55,w3,w1],[w2,w0,w5,w22,w3,w1],[w2,w0,w5,w3,w61,w1],[w2,w0,w5,w3,w7,w1],[w2,w0,w5,w3,w39,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsl : Zo true ZM 8 Zgx := Zf (nl := 91) (nx := Zsj) (Zb Zdy 777 [0xe7f3f0e760e790e7,0xeb2f0e741f2e72b0,0xe7ad0e030345f00,0xb6d00e79d02e31e0,0xe30b2e7331b1b30a,0x55f9d1f0e631b1b2,0x9b2d3e3f29b9b3e6,0x1e672bc3b4f2739b,0x239b8d300fe60b0b,0x2e323bd31e629bdd,0xb60e0b90e0b2e60b,0xb0b2b0e0b83f0e0,0xc3f20ec2f3e0b41f,0xe0bed0b2e45e25e1,0x2270b72e0bfd2240,0x73f42b05e60e200,0x65f00b00e62b44d,0x2e400fe60e70b0bc,0x6e6771e01e60490f,0x71e2b777b0e790e7,0xb0f0e70b0e775f0e,0x2e313135e163f40e,0x34e7a0f777e2b1e7,0xe0b90e0b3b0fb0f,0xba4f0e0b2b0b0b7b,0x4f20ec0f3e0b70e0,0xb4e2b1e25e01e2b9,0xb60f0b0b3e2b0b0,0xe0b88c0fc0f50f0e,0x3734d3c4f3738e60,0x2b0b4b2d385f4b0b,0x70f31e68e2bbe64e,0xb0e9a3f3e95e6fd3,0x9ce60b0e995f3e72,0xc80f2e12e93e7b0e,0x2e65e711f771e623,0x3f0e92b0e944f3e9,0xe7b04f699e670e94,0x2e14e64e91e7b992,0xe7b5e61e01e60e0b,0xb71f3e2b2e7bde93,0xb0e952f0e9794e2,0x61e04e60e932f0e9,0x23e762977223235e,0x78c8ca5f724f776e,0xe7332231e0b3e72b,0x7772f20ed2f1e0b1,0x5f75e60e22e32e0b,0xbbbbc5f0e704fe6b,0x4e650fbb21fbb3e7,0xe76770b0e7d5f0e7,0x7e7b1e6d0f371e63,0xf2e92b2e47b7b9e9,0xf0f884e62431f2f1,0x22f0e90b93e62ad7,0x47b6e19e6d4f61e9,0xb40f1e09140f40f9,0x2b2b1e72e2b11dbd,0x49d001f887e2b81f,0xa2f03d40b88dbdb7,0x4d41edbd3fb3f0b4,0x300306fe68ddbdb0,0x3e0b0c0ce5f0b0b3,0x3e0b70f5f0e0b1e6,0x7b0b4e60b5e6d0f3,0x8b8b1e0f2e15e9be,0x972e01e682f2e92b,0x1f2b2b01fe602f2e,0xb80f5b31f5b0e2b7,0xb14f5b5b0b5be0f0,0x64f9e1f5b5b906f7,0xe2b81f2b2b1ea74f,0x1f51f0b1e2b1e0b6,0x3d16f754fed0b6d6,0xfaa21fc1f62f712f,0xf26fddaa0b0e2b90,0xf0f3e12d92f1ea36,0xb906e4f62e011f00,0xb3bfb93f84f90fbf,0x51f0a0f4401f0e13,0xb3d06b6b60f0461f,0x770f3b3b4b1f46b6,0x3b3b72e0b770b7,0xf56f46fbd3b3b077,0xc06642f0e3b76f66,11]) ZbK Zsi Zsk rfl (by decide +kernel)
def Zsm := Zd Zgx
set_option maxRecDepth 16384 in
lemma Zsn : 18 = Zgx.length := rfl
set_option maxRecDepth 16384 in
def Zgy : List (List Nat) := [[w2,w0,w5,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zso : Zo true ZM 9 Zgy := Zf (nl := 18) (nx := Zsm) (Zb Zdy 38 [0xd7b90f7b2b7bbd7b,0xf2b1e6dd7b60f7b8,0xbad2b70f2b6d2ba0,0xed4dbc80ffd9d662,0x2d6650f3d66]) ZbK Zsl Zsn rfl (by decide +kernel)
def ZCq := Zd Zgy
set_option maxRecDepth 16384 in
lemma ZCr : 1 = Zgy.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqc : ZJ true ZQ ZM 10 := Zp ZS Zso (by decide +kernel)

def stop_T : Nat := 230562969837682636
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,10,14),(3,0,8),(4,2,18),(5,13,45)]
set_option maxHeartbeats 0 in
lemma stop_B : Zu stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma stop_s_0 : Za true stop_R stop_T (17361641481138401520,10,[0,1,4,3,5],false) := Ze (w := 4) stop_B ZS Zqc (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_Z : List Zx := [(17361641481138401520,10,[0,1,4,3,5],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_Z_ok : ∀ p ∈ stop_Z, Za true stop_R stop_T p := by
  intro p hp
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact stop_s_0
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def stop_t : ZC := (stop_C.map (ZE true stop_Z),[],[[]],[2,3,6,7,8,9,10,11,12,13,15,19,23,24,25,27,29,31,34,35,38,39,40,41,42,43,44,48,49,52,53,56,57],[0,1,4,5,14,16,17,18,20,21,22,26,28,30,32,33,36,37,45,46,47,50,51,54,55,58,59,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_tp : Zz true stop_R stop_T stop_t := Zw (Zs stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,8,64,128,256,512,1024,2048,4096,8192,32768,524288,8388608,16777216,33554432,134217728,536870912,2147483648,17179869184,34359738368,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,281474976710656,562949953421312,4503599627370496,9007199254740992,72057594037927936,144115188075855872]
def stop_QM : List Nat := [1,2,16,32,16384,65536,131072,262144,1048576,2097152,4194304,67108864,268435456,1073741824,4294967296,8589934592,68719476736,137438953472,35184372088832,70368744177664,140737488355328,1125899906842624,2251799813685248,18014398509481984,36028797018963968,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := Zd stop_t.cuts
def stop_K16 := Zd (stop_t.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_cfg : Zy true stop_R stop_T stop_E stop_t 1 1 2147483647 33 31 2147483648 (ofL [2147483649,8589934596,34359738384,137438953536,549755814144,2199023256576,8796093026304,35184372105216,140737488420864,562949953683456,2251799814733824,9007199258935296,36028797035741184,144115188142964736,576460752571858944,1073741824,4294967298]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,7]) stop_PM stop_QM stop_C16 stop_K16 := Zt stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def stop_d_10 : List (List Nat) := [[w2,w0,w5,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_l_10 : Zo true stop_T 10 stop_d_10 := Zf (nl := 0) (nx := []) (Zb stop_P 2 [184288]) stop_cfg (Zn true stop_T 9) rfl rfl (by decide +kernel)
def stop_x_10 := Zd stop_d_10
set_option maxRecDepth 16384 in
lemma stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_L : ZJ true stop_R stop_T 11 := Zp stop_B stop_l_10 (by decide +kernel)

def Zcd : Nat := 538751326117037946
def Zdz : List Nat := [0,1,2,3]
def Zqd : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
lemma ZeJ : Zu Zcd Zdz Zqd = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zsp : Za true Zdz Zcd (52428,6,[0,2,3],false) := Ze (w := 2) ZeJ Zcv ZjB (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlk : List Zx := [(52428,6,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoI : ∀ p ∈ Zlk, Za true Zdz Zcd p := by
  intro p hp
  simp only [Zlk, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zsp
set_option maxRecDepth 16384 in
def ZAE : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zil : ZC := (ZAE.map (ZE true Zlk),[],[[]],[1,3,4,5,6,8,9,10],[0,2,7,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zym : Zz true Zdz Zcd Zil := Zw (Zs ZoI (by decide +kernel)) (by decide +kernel)
def Zyn : List Nat := [2,8,16,32,64,256,512,1024]
def Zyo : List Nat := [1,4,128,2048,4096,8192,16384,32768]
def Zsq := Zd Zil.cuts
def Zsr := Zd (Zil.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zss : Zy true Zdz Zcd Zqd Zil 1 1 255 8 8 256 72340172838076673 18446744073709551615 Zyn Zyo Zsq Zsr := Zt ZeJ Zym (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAF : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zgz : List (List Nat) := [[w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zst : Zo true Zcd 6 Zgz := Zf (nl := 0) (nx := []) (Zb ZAF 2 [36832]) Zss (Zn true Zcd 5) rfl rfl (by decide +kernel)
def ZCs := Zd Zgz
set_option maxRecDepth 16384 in
lemma ZCt : 1 = Zgz.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqe : ZJ true Zdz Zcd 7 := Zp ZeJ Zst (by decide +kernel)

def Zce : Nat := 7957419012188434030
def ZdA : List Nat := [0,1,2]
def Zqf : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
lemma ZcP : Zu Zce ZdA Zqf = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zsu : Za true ZdA Zce (240,3,[0,1],false) := Ze (w := 4) ZcP ZX Zaa (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zll : List Zx := [(240,3,[0,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoJ : ∀ p ∈ Zll, Za true ZdA Zce p := by
  intro p hp
  simp only [Zll, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zsu
set_option maxRecDepth 16384 in
def ZAG : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zim : ZC := (ZAG.map (ZE true Zll),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyp : Zz true ZdA Zce Zim := Zw (Zs ZoJ (by decide +kernel)) (by decide +kernel)
def Zyq : List Nat := [2,4,8,32,64]
def Zyr : List Nat := [1,16,128]
def Zsv := Zd Zim.cuts
def Zsw := Zd (Zim.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsx : Zy true ZdA Zce Zqf Zim 1 1 7 5 3 8 4681 32767 Zyq Zyr Zsv Zsw := Zt ZcP Zyp (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAH : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgA : List (List Nat) := [[w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsy : Zo true Zce 3 ZgA := Zf (nl := 0) (nx := []) (Zb ZAH 2 [480]) Zsx (Zn true Zce 2) rfl rfl (by decide +kernel)
def ZCu := Zd ZgA
set_option maxRecDepth 16384 in
lemma ZCv : 1 = ZgA.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zin : ZJ true ZdA Zce 4 := Zp ZcP Zsy (by decide +kernel)

def ZcQ : Nat := 16782920098433788136
def ZeK : List Nat := [0,1,2]
def Zqg : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
lemma Zcf : Zu ZcQ ZeK Zqg = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zqh : List Zx := []
lemma ZoK : ∀ p ∈ Zqh, Za true ZeK ZcQ p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZAI : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zio : ZC := (ZAI.map (ZE true Zqh),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zys : Zz true ZeK ZcQ Zio := Zw (Zs ZoK (by decide +kernel)) (by decide +kernel)
def Zyt : List Nat := [8,32,64,128]
def Zyu : List Nat := [1,2,4,16]
def Zsz := Zd Zio.cuts
def ZsA := Zd (Zio.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsB : Zy true ZeK ZcQ Zqg Zio 0 0 15 4 4 16 4369 65535 Zyt Zyu Zsz ZsA := Zt Zcf Zys (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAJ : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgB : List (List Nat) := [[w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsC : Zo true ZcQ 3 ZgB := Zf (nl := 0) (nx := []) (Zb ZAJ 0 []) ZsB (Zn true ZcQ 2) rfl rfl (by decide +kernel)
def ZCw := Zd ZgB
set_option maxRecDepth 16384 in
lemma ZCx : 1 = ZgB.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZdB : ZJ true ZeK ZcQ 4 := Zp Zcf ZsC (by decide +kernel)

def ZcR : Nat := 3327647950551526958
def ZeL : List Nat := [0,1,2]
def Zqi : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
lemma ZdC : Zu ZcR ZeL Zqi = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zqj : List Zx := []
lemma ZoL : ∀ p ∈ Zqj, Za true ZeL ZcR p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZAK : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zip : ZC := (ZAK.map (ZE true Zqj),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyv : Zz true ZeL ZcR Zip := Zw (Zs ZoL (by decide +kernel)) (by decide +kernel)
def Zyw : List Nat := [2,4,8,32]
def Zyx : List Nat := [1,16,64,128]
def ZsD := Zd Zip.cuts
def ZsE := Zd (Zip.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsF : Zy true ZeL ZcR Zqi Zip 0 0 15 4 4 16 4369 65535 Zyw Zyx ZsD ZsE := Zt ZdC Zyv (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAL : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgC : List (List Nat) := [[w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsG : Zo true ZcR 2 ZgC := Zf (nl := 0) (nx := []) (Zb ZAL 0 []) ZsF (Zn true ZcR 1) rfl rfl (by decide +kernel)
def ZCy := Zd ZgC
set_option maxRecDepth 16384 in
lemma ZCz : 1 = ZgC.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ziq : ZJ true ZeL ZcR 3 := Zp ZdC ZsG (by decide +kernel)

def Zan : Nat := 175080107024450158
def Zbm : List Nat := [0,1,2,3]
def Zqk : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
lemma Zbn : Zu Zan Zbm Zqk = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZsH : Za true Zbm Zan (255,4,[0,1,2],false) := Ze (w := 0) Zbn ZcP Zin (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZsI : Za true Zbm Zan (43690,4,[1,2,3],true) := Ze (w := 1) Zbn Zcf ZdB (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZsJ : Za true Zbm Zan (61680,4,[0,1,3],false) := Ze (w := 4) Zbn ZeH ZpT (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZsK : Za true Zbm Zan (3855,3,[0,1,3],false) := Ze (w := 0) Zbn ZdC Ziq (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZsL : Za true Zbm Zan (240,3,[0,1],false) := Ze (w := 4) Zbn ZX Zaa (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlm : List Zx := [(255,4,[0,1,2],false),(43690,4,[1,2,3],true),(61680,4,[0,1,3],false),(3855,3,[0,1,3],false),(240,3,[0,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoM : ∀ p ∈ Zlm, Za true Zbm Zan p := by
  intro p hp
  simp only [Zlm, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact ZsH
  · exact ZsI
  · exact ZsJ
  · exact ZsK
  · exact ZsL
set_option maxRecDepth 16384 in
def ZAM : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(1,[]),(0,[]),(2,[]),(3,[]),(4,[])]
set_option maxRecDepth 16384 in
def Zir : ZC := (ZAM.map (ZE true Zlm),[],[[]],[1,2,3,5,6,9],[0,4,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyy : Zz true Zbm Zan Zir := Zw (Zs ZoM (by decide +kernel)) (by decide +kernel)
def Zyz : List Nat := [2,4,8,32,64,512]
def ZyA : List Nat := [1,16,128,256,1024,2048,4096,8192,16384,32768]
def ZsM := Zd Zir.cuts
def ZsN := Zd (Zir.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZcA : Zy true Zbm Zan Zqk Zir 6 6 1023 6 10 1024 1127000493261825 1152921504606846975 Zyz ZyA ZsM ZsN := Zt Zbn Zyy (by decide +kernel)
set_option maxRecDepth 16384 in
def ZeM : List (List Nat) := [[5,1,3,4,0,7,6,8,9,13,11,12,10,14,15,17],[16,18,19,2,29,28,26,33,23,34,30,22,24,21,25,20],[27,32,31]]
set_option maxRecDepth 16384 in
def ZgD : List (List Nat) := [[w160,w58,w43],[w58,w205,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsO : Zo true Zan 2 ZgD := Zf (nl := 0) (nx := []) (Zb ZeM 0 []) ZcA (Zn true Zan 1) rfl rfl (by decide +kernel)
def ZsP := Zd ZgD
set_option maxRecDepth 16384 in
lemma ZsQ : 2 = ZgD.length := rfl
set_option maxRecDepth 16384 in
def ZgE : List (List Nat) := [[w136,w52,w58,w5],[w52,w58,w43,w3],[w52,w2,w0,w15],[w58,w43,w3,w7],[w58,w137,w43,w3],[w58,w137,w5,w3],[w58,w43,w161,w3],[w43,w206,w0,w3],[w160,w43,w2,w0],[w160,w2,w0,w5],[0xa2a0a2a0a2a0a2a,w2,w0,w3],[w205,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsR : Zo true Zan 3 ZgE := Zf (nl := 2) (nx := ZsP) (Zb ZeM 4 [22117]) ZcA ZsO ZsQ rfl (by decide +kernel)
def ZsS := Zd ZgE
set_option maxRecDepth 16384 in
lemma ZsT : 12 = ZgE.length := rfl
set_option maxRecDepth 16384 in
def ZgF : List (List Nat) := [[w52,w2,w0,w5,w7],[w58,w138,w0,w5,w3],[0x22002200220022,w2,w0,w5,w3],[0x88008800880088,w2,w0,w5,w3],[w136,w52,w2,w0,w5],[w136,w58,w0,w5,w3],[w52,w58,w2,w5,w3],[w52,w138,w2,w5,w3],[w52,w43,w2,w0,w3],[w58,w43,w0,w5,w3],[w58,w43,w0,w3],[w58,w2,w5,w3,w7],[w138,w2,w5,w3,w7],[w43,w2,w0,w3,w7],[0x2a2a2a2a2a2a2a2a,w2,w0,w5,w3],[w137,w43,w2,w0,w3],[w137,w2,w0,w5,w3],[0x8a8a8a8a8a8a8a8a,w2,w0,w5,w3],[w43,w2,w0,w161,w3],[w43,w2,w0,w3,0xffa0ffa0ffa0ffa0],[w206,w2,w0,w5,w3],[w27,w2,w0,w5,w3],[w2,0xcc44cc44cc44cc44,w0,w5,w3],[w2,w0,0xcceecceecceeccee,w5,w3],[w2,w0,w161,w5,w3],[w2,w0,w15,w3],[w2,w0,w15,w3,w7],[w2,w0,w5,w3,0xff22ff22ff22ff22],[w2,w0,w5,w3,0xff88ff88ff88ff88]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsU : Zo true Zan 4 ZgF := Zf (nl := 12) (nx := ZsS) (Zb ZeM 71 [0x90e1656406132171,0x44581b0b1122a225,0x31a121b213184b38,0x300239002b0010b3,0x37270e05b33b4331,2]) ZcA ZsR ZsT rfl (by decide +kernel)
def ZsV := Zd ZgF
set_option maxRecDepth 16384 in
lemma ZsW : 29 = ZgF.length := rfl
set_option maxRecDepth 16384 in
def ZgG : List (List Nat) := [[w136,w2,w0,w5,w3],[w52,w2,w0,w5,w3],[w191,w2,w0,w3],[w58,w2,w0,w5,w3],[w100,w2,w0,w5,w3],[w138,w2,w0,w5,w3],[w43,w2,w0,w5,w3],[w43,w2,w0,w3],[w2,w28,w0,w5,w3],[w2,w0,w5,w3,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsX : Zo true Zan 5 ZgG := Zf (nl := 29) (nx := ZsV) (Zb ZeM 175 [0x1a0e11e0ab79b844,0xbb1181b00e10e00e,0xe01b002b0b9063e0,0xe05e15e21221e060,0x1547cb432230e153,0x130b4ba0e15b3b1e,0x33230e00e322db1,0x148eb432230e151e,0xc3fb32296b0e151,0x22332e23b10e00e3,0xc42c31c30e20e033,0x2b7b42e15b1e1433,0x3e00e30e2334c134,0x1715c07b4b6b233,0x63e07c6c1e061e]) ZcA ZsU ZsW rfl (by decide +kernel)
def ZsY := Zd ZgG
set_option maxRecDepth 16384 in
lemma ZsZ : 10 = ZgG.length := rfl
set_option maxRecDepth 16384 in
def ZgH : List (List Nat) := [[w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zta : Zo true Zan 6 ZgH := Zf (nl := 10) (nx := ZsY) (Zb ZeM 23 [0x1618b172290b181a,0x2e053b8b1b222b]) ZcA ZsX ZsZ rfl (by decide +kernel)
def ZCA := Zd ZgH
set_option maxRecDepth 16384 in
lemma ZCB : 1 = ZgH.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zln : ZJ true Zbm Zan 7 := Zp Zbn Zta (by decide +kernel)

def Zcg : Nat := 4485090715960753726
def ZdD : List Nat := [0,1,2]
def Zql : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
lemma ZcS : Zu Zcg ZdD Zql = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Ztb : Za true ZdD Zcg (85,3,[1,2],false) := Ze (w := 0) ZcS ZX Zaa (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlo : List Zx := [(85,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoN : ∀ p ∈ Zlo, Za true ZdD Zcg p := by
  intro p hp
  simp only [Zlo, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Ztb
set_option maxRecDepth 16384 in
def ZAN : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zis : ZC := (ZAN.map (ZE true Zlo),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyB : Zz true ZdD Zcg Zis := Zw (Zs ZoN (by decide +kernel)) (by decide +kernel)
def ZyC : List Nat := [2,4,8,16,32]
def ZyD : List Nat := [1,64,128]
def Ztc := Zd Zis.cuts
def Ztd := Zd (Zis.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zte : Zy true ZdD Zcg Zql Zis 1 1 7 5 3 8 4681 32767 ZyC ZyD Ztc Ztd := Zt ZcS ZyB (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAO : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgI : List (List Nat) := [[w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztf : Zo true Zcg 3 ZgI := Zf (nl := 0) (nx := []) (Zb ZAO 2 [480]) Zte (Zn true Zcg 2) rfl rfl (by decide +kernel)
def ZCC := Zd ZgI
set_option maxRecDepth 16384 in
lemma ZCD : 1 = ZgI.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zit : ZJ true ZdD Zcg 4 := Zp ZcS Ztf (by decide +kernel)

def Zch : Nat := 1079191527864536826
def ZdE : List Nat := [0,1,2,3]
def Zqm : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
lemma Ziu : Zu Zch ZdE Zqm = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Ztg : Za true ZdE Zch (52428,4,[0,2,3],false) := Ze (w := 2) Ziu ZcS Zit (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlp : List Zx := [(52428,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoO : ∀ p ∈ Zlp, Za true ZdE Zch p := by
  intro p hp
  simp only [Zlp, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Ztg
set_option maxRecDepth 16384 in
def ZAP : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Ziv : ZC := (ZAP.map (ZE true Zlp),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyE : Zz true ZdE Zch Ziv := Zw (Zs ZoO (by decide +kernel)) (by decide +kernel)
def ZyF : List Nat := [2,8,16,32,64,128,512,1024,2048]
def ZyG : List Nat := [1,4,256,4096,8192,16384,32768]
def Zth := Zd Ziv.cuts
def Zti := Zd (Ziv.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztj : Zy true ZdE Zch Zqm Ziv 1 1 127 9 7 128 72624976668147841 9223372036854775807 ZyF ZyG Zth Zti := Zt Ziu ZyE (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAQ : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgJ : List (List Nat) := [[w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztk : Zo true Zch 4 ZgJ := Zf (nl := 0) (nx := []) (Zb ZAQ 2 [1504]) Ztj (Zn true Zch 3) rfl rfl (by decide +kernel)
def ZCE := Zd ZgJ
set_option maxRecDepth 16384 in
lemma ZCF : 1 = ZgJ.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAR : ZJ true ZdE Zch 5 := Zp Ziu Ztk (by decide +kernel)

def Zci : Nat := 3237011625050123500
def ZdF : List Nat := [0,1,2,3]
def Zqn : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
lemma ZeN : Zu Zci ZdF Zqn = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Ztl : Za true ZdF Zci (65280,4,[0,1,2],false) := Ze (w := 8) ZeN ZaC ZaY (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlq : List Zx := [(65280,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoP : ∀ p ∈ Zlq, Za true ZdF Zci p := by
  intro p hp
  simp only [Zlq, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Ztl
set_option maxRecDepth 16384 in
def ZAS : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Ziw : ZC := (ZAS.map (ZE true Zlq),[],[[]],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyH : Zz true ZdF Zci Ziw := Zw (Zs ZoP (by decide +kernel)) (by decide +kernel)
def ZyI : List Nat := [4,8,32,64,128,1024,2048,8192]
def ZyJ : List Nat := [1,2,16,256,512,4096,16384,32768]
def Ztm := Zd Ziw.cuts
def Ztn := Zd (Ziw.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zto : Zy true ZdF Zci Zqn Ziw 1 1 255 8 8 256 72340172838076673 18446744073709551615 ZyI ZyJ Ztm Ztn := Zt ZeN ZyH (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAT : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgK : List (List Nat) := [[w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztp : Zo true Zci 4 ZgK := Zf (nl := 0) (nx := []) (Zb ZAT 2 [1504]) Zto (Zn true Zci 3) rfl rfl (by decide +kernel)
def ZCG := Zd ZgK
set_option maxRecDepth 16384 in
lemma ZCH : 1 = ZgK.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqo : ZJ true ZdF Zci 5 := Zp ZeN Ztp (by decide +kernel)

def ZcT : Nat := 12948046500200494
def ZeO : List Nat := [0,1,2,3]
def Zqp : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
lemma Zlr : Zu ZcT ZeO Zqp = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zqq : List Zx := []
lemma ZoQ : ∀ p ∈ Zqq, Za true ZeO ZcT p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZAU : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zix : ZC := (ZAU.map (ZE true Zqq),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyK : Zz true ZeO ZcT Zix := Zw (Zs ZoQ (by decide +kernel)) (by decide +kernel)
def ZyL : List Nat := [2,4,8,32]
def ZyM : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def Ztq := Zd Zix.cuts
def Ztr := Zd (Zix.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zts : Zy true ZeO ZcT Zqp Zix 0 0 4095 4 12 4096 68736258049 281474976710655 ZyL ZyM Ztq Ztr := Zt Zlr ZyK (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAV : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgL : List (List Nat) := [[w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztt : Zo true ZcT 3 ZgL := Zf (nl := 0) (nx := []) (Zb ZAV 0 []) Zts (Zn true ZcT 2) rfl rfl (by decide +kernel)
def ZCI := Zd ZgL
set_option maxRecDepth 16384 in
lemma ZCJ : 1 = ZgL.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAW : ZJ true ZeO ZcT 4 := Zp Zlr Ztt (by decide +kernel)

def Zaf : Nat := 13017994337599436
def Zar : List Nat := [0,1,2,3,4]
def Zqr : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,10,14),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
lemma ZaI : Zu Zaf Zar Zqr = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Ztu : Za true Zar Zaf (4042322160,7,[0,1,3,4],false) := Ze (w := 4) ZaI ZjD ZwK (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztv : Za true Zar Zaf (2863311530,7,[1,2,3,4],false) := Ze (w := 1) ZaI ZeJ Zqe (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztw : Za true Zar Zaf (1431655765,7,[1,3,2,4],false) := Ze (w := 0) ZaI Zbn Zln (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztx : Za true Zar Zaf (252645135,5,[1,0,3,4],false) := Ze (w := 0) ZaI Ziu ZAR (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zty : Za true Zar Zaf (16711935,5,[0,1,4,2],false) := Ze (w := 0) ZaI ZeN Zqo (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztz : Za true Zar Zaf (50529027,4,[0,3,4],false) := Ze (w := 0) ZaI ZaC ZaY (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtA : Za true Zar Zaf (21845,4,[1,3,2],false) := Ze (w := 0) ZaI ZcP Zin (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtB : Za true Zar Zaf (1145324612,4,[2,3,4],true) := Ze (w := 2) ZaI Zcf ZdB (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtC : Za true Zar Zaf (4294901760,4,[0,1,2,3],false) := Ze (w := 16) ZaI Zlr ZAW (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtD : Za true Zar Zaf (16711680,3,[0,1,2],false) := Ze (w := 16) ZaI ZdC Ziq (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zls : List Zx := [(4042322160,7,[0,1,3,4],false),(2863311530,7,[1,2,3,4],false),(1431655765,7,[1,3,2,4],false),(252645135,5,[1,0,3,4],false),(16711935,5,[0,1,4,2],false),(50529027,4,[0,3,4],false),(21845,4,[1,3,2],false),(1145324612,4,[2,3,4],true),(4294901760,4,[0,1,2,3],false),(16711680,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoR : ∀ p ∈ Zls, Za true Zar Zaf p := by
  intro p hp
  simp only [Zls, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Ztu
  · exact Ztv
  · exact Ztw
  · exact Ztx
  · exact Zty
  · exact Ztz
  · exact ZtA
  · exact ZtB
  · exact ZtC
  · exact ZtD
set_option maxRecDepth 16384 in
def ZAX : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(1,[]),(2,[]),(1,[(0,0,1)]),(2,[(0,0,2)]),(3,[]),(1,[(0,0,1),(1,2,4)]),(2,[(0,0,2),(1,1,4)]),(0,[(1,1,2)]),(4,[(0,1,3)]),(5,[]),(6,[(0,0,2)]),(0,[(3,1,2)]),(0,[(1,2,3),(3,1,4)]),(2,[(0,0,2),(1,1,4),(3,3,5)]),(2,[(0,0,2),(2,1,4)]),(1,[(0,0,1),(2,2,4)]),(1,[(0,0,1),(1,3,4)]),(2,[(0,0,2),(1,3,4)]),(2,[(0,0,2),(1,0,1)]),(1,[(0,0,1),(1,0,2)]),(1,[(0,0,1),(2,3,4)]),(7,[]),(1,[(2,0,2),(0,0,1)]),(2,[(2,0,1),(0,0,2)]),(2,[(2,0,1),(0,0,2),(1,1,3)]),(2,[(2,0,1),(0,0,2),(1,1,3),(3,5,6)]),(1,[(0,2,3),(0,0,1)]),(1,[(0,0,1),(0,2,3)]),(0,[(0,2,3)]),(1,[(0,0,1),(0,2,3),(1,4,5)]),(0,[(0,0,1),(0,2,3),(1,1,5)]),(1,[(1,2,3),(0,0,1)]),(2,[(1,1,3),(0,0,2)]),(1,[(0,0,1),(1,2,3)]),(2,[(0,0,2),(1,1,3)]),(2,[(0,0,2),(1,1,3),(0,4,5)]),(1,[(0,0,1),(1,2,3),(0,4,5)]),(1,[(0,0,1),(1,2,3),(3,4,5)]),(2,[(0,0,2),(1,1,3),(3,4,5)]),(1,[(2,2,3),(0,0,1)]),(2,[(2,1,3),(0,0,2)]),(0,[(2,2,3)]),(1,[(3,2,3),(0,0,1)]),(0,[(3,2,3)]),(1,[(0,0,2)]),(4,[]),(2,[(0,0,1)]),(2,[(0,0,1),(1,3,4)]),(1,[(0,0,2),(1,3,4)]),(0,[(0,1,2),(1,3,4)]),(6,[]),(1,[(1,0,2)]),(1,[(2,0,3),(1,0,2)]),(1,[(1,0,2),(0,1,4)]),(0,[(1,1,2),(2,3,4)]),(8,[]),(9,[]),(1,[(2,0,2)]),(2,[(2,0,1)]),(2,[(2,0,1),(1,1,3)]),(0,[(2,1,2)]),(1,[(3,0,2),(2,1,4)]),(1,[(3,0,2)]),(1,[(0,0,3)]),(1,[(0,0,3),(1,2,4)]),(0,[(0,1,3),(1,2,4)]),(1,[(1,0,3)]),(0,[(1,1,3)]),(1,[(1,0,3),(0,1,4)]),(1,[(2,0,3)]),(2,[(2,0,3)]),(1,[(3,0,3),(2,1,4)]),(1,[(3,0,3),(1,2,4)]),(1,[(3,0,3)]),(0,[(3,1,3)]),(1,[(0,2,3)]),(1,[(1,2,3)]),(2,[(1,1,3)]),(0,[(1,2,3)]),(2,[(1,1,3),(0,0,4)]),(1,[(1,2,3),(0,0,4)]),(0,[(1,2,3),(0,1,4)]),(1,[(1,2,3),(3,0,4),(2,1,5)]),(1,[(1,2,3),(3,0,4)]),(6,[(0,1,2)]),(1,[(0,0,1),(1,2,3),(0,1,5)]),(1,[(1,2,3),(0,1,4)]),(2,[(1,1,3),(0,2,4)]),(2,[(1,1,3),(0,2,4),(2,0,5)]),(1,[(1,2,3),(0,1,4),(2,0,5)]),(1,[(2,2,3)]),(2,[(2,1,3)]),(1,[(3,2,3)])]
set_option maxRecDepth 16384 in
def Ziy : ZC := (ZAX.map (ZE true Zls),[],[[]],[2,3,6,7,8,9,10,11,12,13,17,18,19,21],[0,1,4,5,14,15,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyN : Zz true Zar Zaf Ziy := Zw (Zs ZoR (by decide +kernel)) (by decide +kernel)
def ZyO : List Nat := [4,8,64,128,256,512,1024,2048,4096,8192,131072,262144,524288,2097152]
def ZyP : List Nat := [1,2,16,32,16384,32768,65536,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def ZtE := Zd Ziy.cuts
def ZtF := Zd (Ziy.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZcB : Zy true Zar Zaf Zqr Ziy 95 95 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) ZyO ZyP ZtE ZtF := Zt ZaI ZyN (by decide +kernel)
set_option maxRecDepth 16384 in
def ZeP : List (List Nat) := [[11,23,52,47,58,10,12,9,5,4,6,45,43,79,80,30],[1,14,69,93,3,13,89,71,92,59,21,57,78,76,68,94],[65,20,33,48,44,72,60,64,75,24,95,96,46,97,100,99],[98,41,34,88,55,39,25,8,19,77,2,40,42,17,22,49],[53,101,102,103,106,104,105,7,18,107,16,73,74,66,50,83],[56,31,32,28,110,109,111,108,112,113,70,0,26,54,120,61],[121,123,126,35,117,119,118,125,124,122,114,115,81,116,67,51],[27,37,38,86,87,15,90,91,84,62,29,36,85,63,82,127],[128,129]]
set_option maxRecDepth 16384 in
def ZgM : List (List Nat) := [[w139,w124,w2,w0,w20],[w2,w0,w125,w103,w20],[w52,w126,w2,w3,w1],[w207,w2,w28,w7,w1],[w208,w162,w2,w3,w1],[w126,w2,w3,w7,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtG : Zo true Zaf 4 ZgM := Zf (nl := 0) (nx := []) (Zb ZeP 3 [343978]) ZcB (Zn true Zaf 3) rfl rfl (by decide +kernel)
def ZtH := Zd ZgM
set_option maxRecDepth 16384 in
lemma ZtI : 6 = ZgM.length := rfl
set_option maxRecDepth 16384 in
def ZgN : List (List Nat) := [[w52,w63,w2,w28,w3,w1],[w52,w2,w28,w3,w1,w20],[w63,w2,w28,w3,w7,w1],[w2,0xc0c0c000c0c0c000,w0,w3,w1,w20],[w2,w28,w0,w3,w1,0xffffffc0ffffffc0],[w2,w28,w3,w7,w1,w20],[w163,w2,w28,w0,w125,w1],[w63,w2,w28,w0,w3,w103],[w63,w2,w0,w15,w3,w1],[w162,w2,w0,w42,w3,w1],[w139,w124,w2,w0,w3,w1],[w139,w2,w28,w0,w1,w20],[w124,w2,w28,w0,w3,w20],[w124,w2,w28,w3,w7,w1],[w2,w28,w0,w3,w103,w20],[w2,w28,w0,w125,w1,w20],[w2,w28,w3,w7,w1,w103],[w2,w0,w15,w3,w1,w20],[w2,w0,w3,w125,w1,w103],[0xffc00000ffc0,w2,w28,w0,w3,w1],[w207,w2,w28,w0,w3,w1],[w208,w2,w0,w3,w1,w20],[w126,w2,w28,w0,w3,w1],[w126,w2,w0,w3,w1],[w126,w2,w0,w3,w1,w20],[w2,w28,0xc0c0ffc0c0c0ffc0,w0,w3,w1],[w2,w28,0xc0ffc0c0c0ffc0c0,w0,w3,w1],[w2,w28,w0,w3,0xff3fff00ff3fff00,w1],[w2,w28,w0,w3,w209,w1],[w2,w28,w0,w3,w1,0xffff3f00ffff3f00],[w2,0xc0c0c0f0c0c0c0f0,w0,w3,w1,w20],[w2,w0,w3,w209,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtJ : Zo true Zaf 5 ZgN := Zf (nl := 6) (nx := ZtH) (Zb ZeP 131 [0xc2d0ec12f12f5ec1,0xc6b986b73f63ffb6,0x83f9d1a0053d0fb6,0xc006b4d41f41f93f,0xdaa0dfb6cafcafcf,0xf09d15d50fb6caa0,0x8a3f05896650d051,0x4d0c3fb3f6b6b5d9,0xd00ad00f00fadad6,0x3dad00f00fad00fa,0x98960119ad00f02d,0xb980571f69661f6b,0x1f55661f6b0d3f16,0xe6571f71f1e50e66,0]) ZcB ZtG ZtI rfl (by decide +kernel)
def ZtK := Zd ZgN
set_option maxRecDepth 16384 in
lemma ZtL : 32 = ZgN.length := rfl
set_option maxRecDepth 16384 in
def ZgO : List (List Nat) := [[w210,w2,w5,w3,w7,w1],[w163,w2,w28,w0,w3,w1],[w52,w63,w2,w0,w5,w3,w1],[w52,w2,w28,w3,w1],[w52,w2,w0,w5,w3,w1,w20],[w52,w2,w5,w3,w1,w9],[w63,w2,w28,w0,w3,w1],[w63,w2,w0,w5,w3,w7,w1],[w2,w28,w0,w22,w3,w1],[w2,w28,w0,w3,w1,w20],[w2,w28,w3,w7,w1],[w2,w0,w5,w3,w7,w1,w20],[0xffcc0000ffcc,w2,w0,w5,w3,w1],[0xcccccc00cccccc,w2,w5,w3,w1],[0xf0f0f000f0f0f0,w2,w0,w3,w1],[0xff00cc00ff00cc,w2,w0,w5,w3,w1],[w162,w2,w0,w5,w3,w1,w20],[w139,w2,w28,w0,w3,w1],[w124,w2,w28,w0,w3,w1],[w2,w28,w0,w3,w125,w1],[w2,w28,w0,w3,w1,w103],[w2,0xc0c0f0f0c0c0f0f0,w0,w3,w1],[w2,0xc0f0c0f0c0f0c0f0,w0,w3,w1],[w2,w91,w0,w5,w3,w1,w20],[w2,w0,w15,w3,w1],[w2,w0,0xf0f0c0c0f0f0c0c0,w3,w1],[w2,w0,w42,w3,w1],[w2,w0,w42,w3,w1,w20],[w2,w0,w5,w3,0xff00ffccff00ffcc,w1],[w2,w0,w5,w3,w204,w1],[w2,w0,w5,w3,w26,w1],[w2,w0,w5,w3,w1,0xffff00ccffff00cc],[w2,w0,w5,w3,w1,0xffff3300ffff3300],[w2,w0,w5,w3,w1,w127],[w2,w5,w3,w13,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtM : Zo true Zaf 6 ZgO := Zf (nl := 32) (nx := ZtK) (Zb ZeP 693 [0x2f1e122f0e1052e0,0xe10f2e6d6600112,0xe50050e1500532f0,0xf5510f6d10f6d7c0,0x63e560f1b1b6d10,0x3fc44ec16469c144,0x4ebd1eec7e06cbe0,0x2427cfc50d57e0ec,0xdec42f42f10c0c2,0x4e400e40e0e3f010,0xf62e9c6c662e41e0,0x69c557c601100652,0x670f0b0b0e69c69c,0x11044fb16566fc2d,0x1f460b80f32d69c0,0xc581f81f1e6f3f68,0xf562f04b4b660e56,0x3e50501515505072,0xf04f82f7d7c0e656,0x7c2e7d7c7c7d7d82,0xfa1f90f91f6b6b7c,0xfa2f92f04d05d0e0,0xe656510100d3db2,0xe1fbfb1e6c1efb55,0xb1f01ab15070fba,0xc1e12d53d50e0c1f,0x706bd1f103dfb127,0x10e94410c0c00c23,0x144113e405b5b04e,0x3e306fe0441e141e,0xe306fe01e45e03e2,0x9941e11e45e03e23,0x1e4114e45b5b02e1,0xf10c2f6b7c2441e1,0x2e20f6ba0f0c0c14,0xf53e07750050ef0f,0x20ff0f551e065d2,0xf0e055b0f0ea50e,0xf52e062e30f86659,0xe00e630f3e056e2,0xe0f0e0c1faa66b0f,0xec0f0ecdc0f1e06,0xe1f0e53e0c0f1ecd,0xf91f0e02e72e0700,0xdd0f1e06f2f4d660,0xd0f2eddd0fd0fddd,0x1f0e62eae1f00d0f,0x3f54d570fa1f4e0b,0xe05e21e01f9e0aa0,0xf2e11e39e11e204f,0x7c1e31e01e3de024,0xc6b6b5d34f13f13f,0xe11e9d9e041f00c0,0x80f5d1f504fe09d4,0x1f1f4e1f1ff1f9e1,0xb1e8d7e01e4be07e,0xb8d1e404fe08d4eb,0x3f5d8d8d3ebb1e4b,0x5e40e6ba0f0c0c02,0xe00e41419490e400,0x5e111f11f0e13e4d,0x5b046e12211f11f,0xe221f004e251f51f,0xe0225e02e20e21f0,0x11e4005e233f33f5,0x4115e4be09494414,0x2e1440e1943e11e,0x1f40f33005e45b44,0x31f31f2e40f31f3,0x15e343f43fbe0330,0x23e11e328e11e33e,0x1e15e31e]) ZcB ZtJ ZtL rfl (by decide +kernel)
def ZtN := Zd ZgO
set_option maxRecDepth 16384 in
lemma ZtO : 35 = ZgO.length := rfl
set_option maxRecDepth 16384 in
def ZgP : List (List Nat) := [[w210,w2,w0,w5,w3,w1],[w163,w2,w0,w5,w3,w1],[w52,w2,w0,w5,w3,w1],[w63,w2,w0,w5,w3,w1],[w121,w2,w0,w5,w3,w1],[w122,w2,w0,w5,w3,w1],[w2,w28,w0,w3,w1],[w2,w40,w0,w5,w3,w1],[w2,w24,w0,w5,w3,w1],[w2,w0,w5,w22,w3,w1],[w2,w0,w5,w3,w7,w1],[w2,w0,w5,w3,w1,w9],[w2,w0,w5,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtP : Zo true Zaf 7 ZgP := Zf (nl := 35) (nx := ZtN) (Zb ZeP 468 [0xe062fbe00eac6ecb,0x4eac1ecb5e02e130,0xe45e026e0fc5e0cb,0xe310e30e8b6edb1,0x8b1edb1c2e35e1b0,0xb0d1bdb2e8b1e35e,0x5e1b20c0c21e31e1,0x1ae00ebc6eeb23e3,0xeeb7e020e072f0e0,0x38e05d0e0eb4ebc1,0xe22d34d38e03d00,0xe0b00e210e25e4c8,0xc5e24c4c2e21c225,0x41e0b60f0b5e24c4,0x2e25e0b1e242d70f,0x2eab4e18116ecc23,0x120e144f3e392f01,0xe139e1cc2e11e39e,0x5edc80e11e35eab1,0xf0e123f012e2c4e1,0xdcdc7e12e230e1d2,0xe91e25e2c2de15e2,0xf94e8991e8991e81,0x3fad1faf2fa0e02,0x1015d0b0f10e1fa,0x5e1d60f0da0f80f1,0x1d2e8c3e35e03e8c,0x5e020e054f1e3ae0,0x805e5c1e39e02e3,0xc2f9e07e21e5c9e,0x25e02e29e00e130e,0x3820eed8e21eed1e,0xe21e4b80f4b3e25e,0x23e3c1f20264f210,0xe37e4ba1f22e4b4e,0x50f50f9e12e23222,0x50f4e1810e50f4e1,0x1fc8e134e1b0f711,0xf30e09e7a2f13e7,0xbe1e0f0e12170f39,0xe3c810e3c4e13c3c,0xe7b4e120e13d7e15,0x2e132e45e7b32f17,0x1c5e2b1e1c0e091f,0x1c5e2b0e1c4e2b1c,0xd90f41e3ba0f3b1c,0x1f04140b2f244244,0x5e3b52fe2f7e3b1b,0xe32e233233]) ZcB ZtM ZtO rfl (by decide +kernel)
def ZtQ := Zd ZgP
set_option maxRecDepth 16384 in
lemma ZtR : 13 = ZgP.length := rfl
set_option maxRecDepth 16384 in
def ZgQ : List (List Nat) := [[w2,w0,w5,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtS : Zo true Zaf 8 ZgQ := Zf (nl := 13) (nx := ZtQ) (Zb ZeP 27 [0x4e9bfdfd5e9b1efd,0xf70f1e5b60f5bfd,0xb3dfc90f80f4d2db,0x5d0de0fa0f5e5]) ZcB ZtP ZtR rfl (by decide +kernel)
def ZCK := Zd ZgQ
set_option maxRecDepth 16384 in
lemma ZCL : 1 = ZgQ.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAY : ZJ true Zar Zaf 9 := Zp ZaI ZtS (by decide +kernel)

def ZaZ : Nat := 574780672900204538
def ZbG : List Nat := [0,1,2,3]
def Zqs : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
lemma ZbH : Zu ZaZ ZbG Zqs = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZtT : Za true ZbG ZaZ (3855,4,[0,3,1],false) := Ze (w := 0) ZbH ZcP Zin (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtU : Za true ZbG ZaZ (13107,4,[0,2,3],false) := Ze (w := 0) ZbH ZcS Zit (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtV : Za true ZbG ZaZ (52428,4,[0,2,3],false) := Ze (w := 2) ZbH Zdv Zld (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtW : Za true ZbG ZaZ (4369,3,[2,3],false) := Ze (w := 0) ZbH ZX Zaa (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlt : List Zx := [(3855,4,[0,3,1],false),(13107,4,[0,2,3],false),(52428,4,[0,2,3],false),(4369,3,[2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoS : ∀ p ∈ Zlt, Za true ZbG ZaZ p := by
  intro p hp
  simp only [Zlt, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ZtT
  · exact ZtU
  · exact ZtV
  · exact ZtW
set_option maxRecDepth 16384 in
def ZAZ : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
set_option maxRecDepth 16384 in
def Ziz : ZC := (ZAZ.map (ZE true Zlt),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyQ : Zz true ZbG ZaZ Ziz := Zw (Zs ZoS (by decide +kernel)) (by decide +kernel)
def ZyR : List Nat := [2,8,16,32,64,128,256,512,1024]
def ZyS : List Nat := [1,4,2048,4096,8192,16384,32768]
def ZtX := Zd Ziz.cuts
def ZtY := Zd (Ziz.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtZ : Zy true ZbG ZaZ Zqs Ziz 4 4 127 9 7 128 72624976668147841 9223372036854775807 ZyR ZyS ZtX ZtY := Zt ZbH ZyQ (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBa : List (List Nat) := [[3,0,1,2]]
set_option maxRecDepth 16384 in
def ZgR : List (List Nat) := [[w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zua : Zo true ZaZ 5 ZgR := Zf (nl := 0) (nx := []) (Zb ZBa 13 [0x32e21e13e01e15e0,481]) ZtZ (Zn true ZaZ 4) rfl rfl (by decide +kernel)
def ZCM := Zd ZgR
set_option maxRecDepth 16384 in
lemma ZCN : 1 = ZgR.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zlu : ZJ true ZbG ZaZ 6 := Zp ZbH Zua (by decide +kernel)

def Zba : Nat := 465566715463730806
def Zcj : List Nat := [0,1,2,3]
def Zqt : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
lemma ZcU : Zu Zba Zcj Zqt = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zub : Za true Zcj Zba (13107,3,[0,2,3],false) := Ze (w := 0) ZcU ZdC Ziq (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zuc : Za true Zcj Zba (21845,3,[1,2,3],false) := Ze (w := 0) ZcU ZdC Ziq (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zud : Za true Zcj Zba (15,3,[0,1],false) := Ze (w := 0) ZcU ZX Zaa (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlv : List Zx := [(13107,3,[0,2,3],false),(21845,3,[1,2,3],false),(15,3,[0,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoT : ∀ p ∈ Zlv, Za true Zcj Zba p := by
  intro p hp
  simp only [Zlv, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Zub
  · exact Zuc
  · exact Zud
set_option maxRecDepth 16384 in
def ZBb : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
def ZiA : ZC := (ZBb.map (ZE true Zlv),[],[[]],[1,2,4,5,6,9,10],[0,3,7,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyT : Zz true Zcj Zba ZiA := Zw (Zs ZoT (by decide +kernel)) (by decide +kernel)
def ZyU : List Nat := [2,4,16,32,64,512,1024]
def ZyV : List Nat := [1,8,128,256,2048,4096,8192,16384,32768]
def Zue := Zd ZiA.cuts
def Zuf := Zd (ZiA.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zkw : Zy true Zcj Zba Zqt ZiA 3 3 511 7 9 512 18049651735527937 9223372036854775807 ZyU ZyV Zue Zuf := Zt ZcU ZyT (by decide +kernel)
set_option maxRecDepth 16384 in
def Zqu : List (List Nat) := [[2,0,3,1]]
set_option maxRecDepth 16384 in
def ZgS : List (List Nat) := [[w2,w0,w21,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zug : Zo true Zba 4 ZgS := Zf (nl := 0) (nx := []) (Zb Zqu 1 [1]) Zkw (Zn true Zba 3) rfl rfl (by decide +kernel)
def Zuh := Zd ZgS
set_option maxRecDepth 16384 in
lemma Zui : 1 = ZgS.length := rfl
set_option maxRecDepth 16384 in
def ZgT : List (List Nat) := [[w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuj : Zo true Zba 5 ZgT := Zf (nl := 1) (nx := Zuh) (Zb Zqu 6 [0x4fe01321]) Zkw Zug Zui rfl (by decide +kernel)
def ZCO := Zd ZgT
set_option maxRecDepth 16384 in
lemma ZCP : 1 = ZgT.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqv : ZJ true Zcj Zba 6 := Zp ZcU Zuj (by decide +kernel)

def Zas : Nat := 465835563236653818
def Zbb : List Nat := [0,1,2,3,4]
def Zqw : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,0,4),(3,20,28),(4,2,18)]
set_option maxHeartbeats 0 in
lemma ZbI : Zu Zas Zbb Zqw = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zuk : Za true Zbb Zas (4278255360,6,[0,1,2,4],false) := Ze (w := 8) ZbI Zca Zlg (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zul : Za true Zbb Zas (3435973836,6,[2,3,0,4],false) := Ze (w := 2) ZbI ZbH Zlu (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zum : Za true Zbb Zas (1431655765,5,[1,2,4,3],false) := Ze (w := 0) ZbI ZeN Zqo (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zun : Za true Zbb Zas (983055,4,[0,1,4],false) := Ze (w := 0) ZbI ZcN Zig (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zuo : Za true Zbb Zas (983040,3,[0,1],false) := Ze (w := 16) ZbI ZX Zaa (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zup : Za true Zbb Zas (4294901760,6,[0,1,2,3],false) := Ze (w := 16) ZbI ZcU Zqv (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlw : List Zx := [(4278255360,6,[0,1,2,4],false),(3435973836,6,[2,3,0,4],false),(1431655765,5,[1,2,4,3],false),(983055,4,[0,1,4],false),(983040,3,[0,1],false),(4294901760,6,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoU : ∀ p ∈ Zlw, Za true Zbb Zas p := by
  intro p hp
  simp only [Zlw, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Zuk
  · exact Zul
  · exact Zum
  · exact Zun
  · exact Zuo
  · exact Zup
set_option maxRecDepth 16384 in
def ZBc : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(1,0,2)]),(3,[]),(0,[(1,0,2)]),(4,[]),(1,[(0,0,1),(1,0,2)]),(2,[(2,1,3)]),(5,[]),(1,[(0,0,1)])]
set_option maxRecDepth 16384 in
def ZiB : ZC := (ZBc.map (ZE true Zlw),[],[[]],[1,3,4,5,6,7,9,11,12,13,14,15,17,18,20,21,22,25,26],[0,2,8,10,16,19,23,24,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyW : Zz true Zbb Zas ZiB := Zw (Zs ZoU (by decide +kernel)) (by decide +kernel)
def ZyX : List Nat := [2,8,16,32,64,128,512,2048,4096,8192,16384,32768,131072,262144,1048576,2097152,4194304,33554432,67108864]
def ZyY : List Nat := [1,4,256,1024,65536,524288,8388608,16777216,134217728,268435456,536870912,1073741824,2147483648]
def Zuq := Zd ZiB.cuts
def Zur := Zd (ZiB.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZgU : Zy true Zbb Zas Zqw ZiB 11 11 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) ZyX ZyY Zuq Zur := Zt ZbI ZyW (by decide +kernel)
set_option maxRecDepth 16384 in
def Zlx : List (List Nat) := [[6,9,1,4,3,0,2,10,5,11,7,8,12]]
set_option maxRecDepth 16384 in
def ZgV : List (List Nat) := [[w2,w0,w6,w71,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zus : Zo true Zas 5 ZgV := Zf (nl := 0) (nx := []) (Zb Zlx 7 [0xb8e0aa]) ZgU (Zn true Zas 4) rfl rfl (by decide +kernel)
def Zut := Zd ZgV
set_option maxRecDepth 16384 in
lemma Zuu : 1 = ZgV.length := rfl
set_option maxRecDepth 16384 in
def ZgW : List (List Nat) := [[w2,w0,w6,w5,w1],[w2,w0,w5,w71,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuv : Zo true Zas 6 ZgW := Zf (nl := 1) (nx := Zut) (Zb Zlx 27 [0xe64412fe095e31e7,0xe093360e03e44e00,0x3e01e85]) ZgU Zus Zuu rfl (by decide +kernel)
def Zuw := Zd ZgW
set_option maxRecDepth 16384 in
lemma Zux : 2 = ZgW.length := rfl
set_option maxRecDepth 16384 in
def ZgX : List (List Nat) := [[w2,w0,w5,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuy : Zo true Zas 7 ZgX := Zf (nl := 2) (nx := Zuw) (Zb Zlx 21 [0x21e10e53361b61e2,0x7e11e5952e16e]) ZgU Zuv Zux rfl (by decide +kernel)
def ZCQ := Zd ZgX
set_option maxRecDepth 16384 in
lemma ZCR : 1 = ZgX.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBd : ZJ true Zbb Zas 8 := Zp ZbI Zuy (by decide +kernel)

def Zck : Nat := 1932320149290941168
def ZdG : List Nat := [0,1,2,3,4]
def Zqx : List (Nat × Nat × Nat) := [(0,8,9),(1,21,23),(2,0,4),(3,1,9),(4,5,21)]
set_option maxHeartbeats 0 in
lemma ZiC : Zu Zck ZdG Zqx = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zuz : Za true ZdG Zck (4294901760,7,[0,1,2,3],false) := Ze (w := 16) ZiC Zbz Zol (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zly : List Zx := [(4294901760,7,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoV : ∀ p ∈ Zly, Za true ZdG Zck p := by
  intro p hp
  simp only [Zly, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zuz
set_option maxRecDepth 16384 in
def ZBe : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiD : ZC := (ZBe.map (ZE true Zly),[],[[]],[4,5,6,7,9,11,12,13,14,15,20,22,23,25,27,28],[0,1,2,3,8,10,16,17,18,19,21,24,26,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyZ : Zz true ZdG Zck ZiD := Zw (Zs ZoV (by decide +kernel)) (by decide +kernel)
def Zza : List Nat := [16,32,64,128,512,2048,4096,8192,16384,32768,1048576,4194304,8388608,33554432,134217728,268435456]
def Zzb : List Nat := [1,2,4,8,256,1024,65536,131072,262144,524288,2097152,16777216,67108864,536870912,1073741824,2147483648]
def ZuA := Zd ZiD.cuts
def ZuB := Zd (ZiD.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuC : Zy true ZdG Zck Zqx ZiD 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) Zza Zzb ZuA ZuB := Zt ZiC ZyZ (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBf : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgY : List (List Nat) := [[w2,w0,w5,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuD : Zo true Zck 7 ZgY := Zf (nl := 0) (nx := []) (Zb ZBf 2 [118752]) ZuC (Zn true Zck 6) rfl rfl (by decide +kernel)
def ZCS := Zd ZgY
set_option maxRecDepth 16384 in
lemma ZCT : 1 = ZgY.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBg : ZJ true ZdG Zck 8 := Zp ZiC ZuD (by decide +kernel)

def Zcl : Nat := 17920441809087116
def ZdH : List Nat := [0,1,2,3,4]
def Zqy : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,1,9),(4,0,16)]
set_option maxHeartbeats 0 in
lemma ZiE : Zu Zcl ZdH Zqy = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZuE : Za true ZdH Zcl (2863311530,6,[1,2,3,4],false) := Ze (w := 1) ZiE ZbH Zlu (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlz : List Zx := [(2863311530,6,[1,2,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoW : ∀ p ∈ Zlz, Za true ZdH Zcl p := by
  intro p hp
  simp only [Zlz, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZuE
set_option maxRecDepth 16384 in
def ZBh : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiF : ZC := (ZBh.map (ZE true Zlz),[],[[]],[2,3,7,9,11,13,15,16,17,18,19,20,21],[0,1,4,5,6,8,10,12,14,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzc : Zz true ZdH Zcl ZiF := Zw (Zs ZoW (by decide +kernel)) (by decide +kernel)
def Zzd : List Nat := [4,8,128,512,2048,8192,32768,65536,131072,262144,524288,1048576,2097152]
def Zze : List Nat := [1,2,16,32,64,256,1024,4096,16384,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def ZuF := Zd ZiF.cuts
def ZuG := Zd (ZiF.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuH : Zy true ZdH Zcl Zqy ZiF 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) Zzd Zze ZuF ZuG := Zt ZiE Zzc (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBi : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgZ : List (List Nat) := [[w2,w0,w5,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuI : Zo true Zcl 6 ZgZ := Zf (nl := 0) (nx := []) (Zb ZBi 2 [126944]) ZuH (Zn true Zcl 5) rfl rfl (by decide +kernel)
def ZCU := Zd ZgZ
set_option maxRecDepth 16384 in
lemma ZCV : 1 = ZgZ.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBj : ZJ true ZdH Zcl 7 := Zp ZiE ZuI (by decide +kernel)

def ZcV : Nat := 9845019008500271264
def ZeQ : List Nat := [0,1,2,3]
def Zqz : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
lemma ZeR : Zu ZcV ZeQ Zqz = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZqA : List Zx := []
lemma ZoX : ∀ p ∈ ZqA, Za true ZeQ ZcV p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZBk : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZiG : ZC := (ZBk.map (ZE true ZqA),[],[[]],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzf : Zz true ZeQ ZcV ZiG := Zw (Zs ZoX (by decide +kernel)) (by decide +kernel)
def Zzg : List Nat := [32,128,2048,32768]
def Zzh : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384]
def ZuJ := Zd ZiG.cuts
def ZuK := Zd (ZiG.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuL : Zy true ZeQ ZcV Zqz ZiG 0 0 4095 4 12 4096 68736258049 281474976710655 Zzg Zzh ZuJ ZuK := Zt ZeR Zzf (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBl : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zha : List (List Nat) := [[w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuM : Zo true ZcV 3 Zha := Zf (nl := 0) (nx := []) (Zb ZBl 0 []) ZuL (Zn true ZcV 2) rfl rfl (by decide +kernel)
def ZCW := Zd Zha
set_option maxRecDepth 16384 in
lemma ZCX : 1 = Zha.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZlA : ZJ true ZeQ ZcV 4 := Zp ZeR ZuM (by decide +kernel)

def ZaJ : Nat := 12144234299596012736
def Zbo : List Nat := [0,1,2,3,4]
def ZqB : List (Nat × Nat × Nat) := [(0,18,19),(1,4,6),(2,2,6),(3,2,10),(4,3,19)]
set_option maxHeartbeats 0 in
lemma Zcm : Zu ZaJ Zbo ZqB = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZuN : Za true Zbo ZaJ (252645135,4,[1,0,3,4],false) := Ze (w := 0) Zcm ZeR ZlA (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuO : Za true Zbo ZaJ (202116108,3,[0,3,4],false) := Ze (w := 2) Zcm Zbw Zcw (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuP : Za true Zbo ZaJ (16711935,4,[1,0,2,4],false) := Ze (w := 0) Zcm ZeR ZlA (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuQ : Za true Zbo ZaJ (13369548,3,[0,2,4],false) := Ze (w := 2) Zcm Zbw Zcw (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuR : Za true Zbo ZaJ (21845,4,[1,2,3],false) := Ze (w := 0) Zcm Zcf ZdB (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZlB : List Zx := [(252645135,4,[1,0,3,4],false),(202116108,3,[0,3,4],false),(16711935,4,[1,0,2,4],false),(13369548,3,[0,2,4],false),(21845,4,[1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoY : ∀ p ∈ ZlB, Za true Zbo ZaJ p := by
  intro p hp
  simp only [ZlB, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact ZuN
  · exact ZuO
  · exact ZuP
  · exact ZuQ
  · exact ZuR
set_option maxRecDepth 16384 in
def ZBm : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
set_option maxRecDepth 16384 in
def ZiH : ZC := (ZBm.map (ZE true ZlB),[],[[]],[6,7,10,11,12,13,14,15,19,23,27,29,31],[0,1,2,3,4,5,8,9,16,17,18,20,21,22,24,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzi : Zz true Zbo ZaJ ZiH := Zw (Zs ZoY (by decide +kernel)) (by decide +kernel)
def Zzj : List Nat := [64,128,1024,2048,4096,8192,16384,32768,524288,8388608,134217728,536870912,2147483648]
def Zzk : List Nat := [1,2,4,8,16,32,256,512,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,1073741824]
def ZuS := Zd ZiH.cuts
def ZuT := Zd (ZiH.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zkx : Zy true Zbo ZaJ ZqB ZiH 5 5 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) Zzj Zzk ZuS ZuT := Zt Zcm Zzi (by decide +kernel)
set_option maxRecDepth 16384 in
def ZqC : List (List Nat) := [[4,1,3,0,2,5]]
set_option maxRecDepth 16384 in
def Zhb : List (List Nat) := [[w2,w0,w5,w3,w39,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuU : Zo true ZaJ 5 Zhb := Zf (nl := 0) (nx := []) (Zb ZqC 1 [3]) Zkx (Zn true ZaJ 4) rfl rfl (by decide +kernel)
def ZuV := Zd Zhb
set_option maxRecDepth 16384 in
lemma ZuW : 1 = Zhb.length := rfl
set_option maxRecDepth 16384 in
def Zhc : List (List Nat) := [[w2,w0,w5,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuX : Zo true ZaJ 6 Zhc := Zf (nl := 1) (nx := ZuV) (Zb ZqC 14 [0x541e01e21e100fe0,385091]) Zkx ZuU ZuW rfl (by decide +kernel)
def ZCY := Zd Zhc
set_option maxRecDepth 16384 in
lemma ZCZ : 1 = Zhc.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBn : ZJ true Zbo ZaJ 7 := Zp Zcm ZuX (by decide +kernel)

def Zcn : Nat := 12154297287713799420
def ZdI : List Nat := [0,1,2,3,4]
def ZqD : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,0,4),(3,6,14),(4,4,20)]
set_option maxHeartbeats 0 in
lemma ZiI : Zu Zcn ZdI ZqD = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZuY : Za true ZdI Zcn (1431655765,7,[1,2,3,4],false) := Ze (w := 0) ZiI Zbn Zln (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZlC : List Zx := [(1431655765,7,[1,2,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoZ : ∀ p ∈ ZlC, Za true ZdI Zcn p := by
  intro p hp
  simp only [ZlC, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZuY
set_option maxRecDepth 16384 in
def ZBo : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiJ : ZC := (ZBo.map (ZE true ZlC),[],[[]],[2,3,4,5,6,7,10,11,12,13,15,18,19,21,23,27,29,31],[0,1,8,9,14,16,17,20,22,24,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzl : Zz true ZdI Zcn ZiJ := Zw (Zs ZoZ (by decide +kernel)) (by decide +kernel)
def Zzm : List Nat := [4,8,16,32,64,128,1024,2048,4096,8192,32768,262144,524288,2097152,8388608,134217728,536870912,2147483648]
def Zzn : List Nat := [1,2,256,512,16384,65536,131072,1048576,4194304,16777216,33554432,67108864,268435456,1073741824]
def ZuZ := Zd ZiJ.cuts
def Zva := Zd (ZiJ.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvb : Zy true ZdI Zcn ZqD ZiJ 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) Zzm Zzn ZuZ Zva := Zt ZiI Zzl (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBp : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhd : List (List Nat) := [[w2,w0,w5,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvc : Zo true Zcn 7 Zhd := Zf (nl := 0) (nx := []) (Zb ZBp 2 [118752]) Zvb (Zn true Zcn 6) rfl rfl (by decide +kernel)
def ZDa := Zd Zhd
set_option maxRecDepth 16384 in
lemma ZDb : 1 = Zhd.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBq : ZJ true ZdI Zcn 8 := Zp ZiI Zvc (by decide +kernel)

def Zco : Nat := 17802519186980684
def ZdJ : List Nat := [0,1,2,3,4]
def ZqE : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,3,7),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
lemma ZiK : Zu Zco ZdJ ZqE = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zvd : Za true ZdJ Zco (4042322160,7,[0,3,4,1],false) := Ze (w := 4) ZiK Zgh Zod (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZlD : List Zx := [(4042322160,7,[0,3,4,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zpa : ∀ p ∈ ZlD, Za true ZdJ Zco p := by
  intro p hp
  simp only [ZlD, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zvd
set_option maxRecDepth 16384 in
def ZBr : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiL : ZC := (ZBr.map (ZE true ZlD),[],[[]],[2,3,6,8,9,10,11,12,13,16,17,18,19,20,21],[0,1,4,5,7,14,15,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzo : Zz true ZdJ Zco ZiL := Zw (Zs Zpa (by decide +kernel)) (by decide +kernel)
def Zzp : List Nat := [4,8,64,256,512,1024,2048,4096,8192,65536,131072,262144,524288,1048576,2097152]
def Zzq : List Nat := [1,2,16,32,128,16384,32768,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def Zve := Zd ZiL.cuts
def Zvf := Zd (ZiL.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvg : Zy true ZdJ Zco ZqE ZiL 1 1 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) Zzp Zzq Zve Zvf := Zt ZiK Zzo (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBs : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhe : List (List Nat) := [[w2,w0,w5,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvh : Zo true Zco 7 Zhe := Zf (nl := 0) (nx := []) (Zb ZBs 2 [135136]) Zvg (Zn true Zco 6) rfl rfl (by decide +kernel)
def ZDc := Zd Zhe
set_option maxRecDepth 16384 in
lemma ZDd : 1 = Zhe.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBt : ZJ true ZdJ Zco 8 := Zp ZiK Zvh (by decide +kernel)

def Zcp : Nat := 1935134942008376058
def ZdK : List Nat := [0,1,2,3,4]
def ZqF : List (Nat × Nat × Nat) := [(0,0,1),(1,21,23),(2,0,4),(3,22,30),(4,5,21)]
set_option maxHeartbeats 0 in
lemma ZiM : Zu Zcp ZdK ZqF = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zvi : Za true ZdK Zcp (4294901760,6,[0,1,2,3],false) := Ze (w := 16) ZiM Zdl Zxj (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZlE : List Zx := [(4294901760,6,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zpb : ∀ p ∈ ZlE, Za true ZdK Zcp p := by
  intro p hp
  simp only [ZlE, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zvi
set_option maxRecDepth 16384 in
def ZBu : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiN : ZC := (ZBu.map (ZE true ZlE),[],[[]],[1,3,4,5,6,7,9,11,12,13,14,15,17,19,20,22,23,25,27,28],[0,2,8,10,16,18,21,24,26,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzr : Zz true ZdK Zcp ZiN := Zw (Zs Zpb (by decide +kernel)) (by decide +kernel)
def Zzs : List Nat := [2,8,16,32,64,128,512,2048,4096,8192,16384,32768,131072,524288,1048576,4194304,8388608,33554432,134217728,268435456]
def Zzt : List Nat := [1,4,256,1024,65536,262144,2097152,16777216,67108864,536870912,1073741824,2147483648]
def Zvj := Zd ZiN.cuts
def Zvk := Zd (ZiN.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvl : Zy true ZdK Zcp ZqF ZiN 1 1 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) Zzs Zzt Zvj Zvk := Zt ZiM Zzr (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBv : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhf : List (List Nat) := [[w2,w0,w5,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvm : Zo true Zcp 6 Zhf := Zf (nl := 0) (nx := []) (Zb ZBv 2 [143328]) Zvl (Zn true Zcp 5) rfl rfl (by decide +kernel)
def ZDe := Zd Zhf
set_option maxRecDepth 16384 in
lemma ZDf : 1 = Zhf.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBw : ZJ true ZdK Zcp 7 := Zp ZiM Zvm (by decide +kernel)

def Zcq : Nat := 65303191044489448
def ZdL : List Nat := [0,1,2,3]
def ZqG : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
lemma ZiO : Zu Zcq ZdL ZqG = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zvn : Za true ZdL Zcq (255,4,[0,1,2],false) := Ze (w := 0) ZiO Zcf ZdB (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZlF : List Zx := [(255,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zpc : ∀ p ∈ ZlF, Za true ZdL Zcq p := by
  intro p hp
  simp only [ZlF, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zvn
set_option maxRecDepth 16384 in
def ZBx : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiP : ZC := (ZBx.map (ZE true ZlF),[],[[]],[3,5,6,7],[0,1,2,4,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzu : Zz true ZdL Zcq ZiP := Zw (Zs Zpc (by decide +kernel)) (by decide +kernel)
def Zzv : List Nat := [8,32,64,128]
def Zzw : List Nat := [1,2,4,16,256,512,1024,2048,4096,8192,16384,32768]
def Zvo := Zd ZiP.cuts
def Zvp := Zd (ZiP.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvq : Zy true ZdL Zcq ZqG ZiP 1 1 4095 4 12 4096 68736258049 281474976710655 Zzv Zzw Zvo Zvp := Zt ZiO Zzu (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBy : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhg : List (List Nat) := [[w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvr : Zo true Zcq 4 Zhg := Zf (nl := 0) (nx := []) (Zb ZBy 2 [992]) Zvq (Zn true Zcq 3) rfl rfl (by decide +kernel)
def ZDg := Zd Zhg
set_option maxRecDepth 16384 in
lemma ZDh : 1 = Zhg.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBz : ZJ true ZdL Zcq 5 := Zp ZiO Zvr (by decide +kernel)

def Zcr : Nat := 16927037485566454504
def ZdM : List Nat := [0,1,2,3]
def ZqH : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
lemma ZiQ : Zu Zcr ZdM ZqH = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zvs : Za true ZdM Zcr (255,4,[0,1,2],false) := Ze (w := 0) ZiQ Zcf ZdB (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZlG : List Zx := [(255,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zpd : ∀ p ∈ ZlG, Za true ZdM Zcr p := by
  intro p hp
  simp only [ZlG, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zvs
set_option maxRecDepth 16384 in
def ZBA : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiR : ZC := (ZBA.map (ZE true ZlG),[],[[]],[3,5,6,7,9,11,13,14,15],[0,1,2,4,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzx : Zz true ZdM Zcr ZiR := Zw (Zs Zpd (by decide +kernel)) (by decide +kernel)
def Zzy : List Nat := [8,32,64,128,512,2048,8192,16384,32768]
def Zzz : List Nat := [1,2,4,16,256,1024,4096]
def Zvt := Zd ZiR.cuts
def Zvu := Zd (ZiR.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvv : Zy true ZdM Zcr ZqH ZiR 1 1 127 9 7 128 72624976668147841 9223372036854775807 Zzy Zzz Zvt Zvu := Zt ZiQ Zzx (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBB : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhh : List (List Nat) := [[w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvw : Zo true Zcr 4 Zhh := Zf (nl := 0) (nx := []) (Zb ZBB 2 [992]) Zvv (Zn true Zcr 3) rfl rfl (by decide +kernel)
def ZDi := Zd Zhh
set_option maxRecDepth 16384 in
lemma ZDj : 1 = Zhh.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBC : ZJ true ZdM Zcr 5 := Zp ZiQ Zvw (by decide +kernel)

def Zcs : Nat := 1943895850660535034
def ZdN : List Nat := [0,1,2,3]
def ZqI : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
lemma ZiS : Zu Zcs ZdN ZqI = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zvx : Za true ZdN Zcs (65280,4,[0,1,2],false) := Ze (w := 8) ZiS ZjK Zxq (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZlH : List Zx := [(65280,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zpe : ∀ p ∈ ZlH, Za true ZdN Zcs p := by
  intro p hp
  simp only [ZlH, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zvx
set_option maxRecDepth 16384 in
def ZBD : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiT : ZC := (ZBD.map (ZE true ZlH),[],[[]],[1,3,4,5,6,7,9,11,12],[0,2,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzA : Zz true ZdN Zcs ZiT := Zw (Zs Zpe (by decide +kernel)) (by decide +kernel)
def ZzB : List Nat := [2,8,16,32,64,128,512,2048,4096]
def ZzC : List Nat := [1,4,256,1024,8192,16384,32768]
def Zvy := Zd ZiT.cuts
def Zvz := Zd (ZiT.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvA : Zy true ZdN Zcs ZqI ZiT 1 1 127 9 7 128 72624976668147841 9223372036854775807 ZzB ZzC Zvy Zvz := Zt ZiS ZzA (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBE : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhi : List (List Nat) := [[w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvB : Zo true Zcs 4 Zhi := Zf (nl := 0) (nx := []) (Zb ZBE 2 [1504]) ZvA (Zn true Zcs 3) rfl rfl (by decide +kernel)
def ZDk := Zd Zhi
set_option maxRecDepth 16384 in
lemma ZDl : 1 = Zhi.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBF : ZJ true ZdN Zcs 5 := Zp ZiS ZvB (by decide +kernel)

def Zct : Nat := 3241515293398019324
def ZdO : List Nat := [0,1,2,3]
def ZqJ : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
lemma ZiU : Zu Zct ZdO ZqJ = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZvC : Za true ZdO Zct (65280,4,[0,1,2],false) := Ze (w := 8) ZiU ZaC ZaY (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZlI : List Zx := [(65280,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zpf : ∀ p ∈ ZlI, Za true ZdO Zct p := by
  intro p hp
  simp only [ZlI, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZvC
set_option maxRecDepth 16384 in
def ZBG : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiV : ZC := (ZBG.map (ZE true ZlI),[],[[]],[2,3,4,5,6,7,10,11,13],[0,1,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzD : Zz true ZdO Zct ZiV := Zw (Zs Zpf (by decide +kernel)) (by decide +kernel)
def ZzE : List Nat := [4,8,16,32,64,128,1024,2048,8192]
def ZzF : List Nat := [1,2,256,512,4096,16384,32768]
def ZvD := Zd ZiV.cuts
def ZvE := Zd (ZiV.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvF : Zy true ZdO Zct ZqJ ZiV 1 1 127 9 7 128 72624976668147841 9223372036854775807 ZzE ZzF ZvD ZvE := Zt ZiU ZzD (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBH : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zhj : List (List Nat) := [[w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvG : Zo true Zct 4 Zhj := Zf (nl := 0) (nx := []) (Zb ZBH 2 [1504]) ZvF (Zn true Zct 3) rfl rfl (by decide +kernel)
def ZDm := Zd Zhj
set_option maxRecDepth 16384 in
lemma ZDn : 1 = Zhj.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZBI : ZJ true ZdO Zct 5 := Zp ZiU ZvG (by decide +kernel)

def Zj : Nat := 18216181103871868979
set_option maxHeartbeats 0 in
lemma ZvH : Zj < 2 ^ 64 := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZvI : ZaX Zj stop_T = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZvJ : Za true stop_R stop_T (6148914691236517205,9,[5,3,2,1,4],false) := Ze (w := 0) stop_B ZaI ZAY (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvK : Za true stop_R stop_T (12297829382473034410,8,[1,4,3,2,5],false) := Ze (w := 1) stop_B ZbI ZBd (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvL : Za true stop_R stop_T (17361641481138401520,10,[0,1,4,3,5],false) := Ze (w := 4) stop_B ZS Zqc (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvM : Za true stop_R stop_T (3689348814741910323,8,[4,0,3,5,2],false) := Ze (w := 0) stop_B ZiC ZBg (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvN : Za true stop_R stop_T (4222189076152335,6,[0,5,1,4],false) := Ze (w := 0) stop_B ZcO ZpY (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvO : Za true stop_R stop_T (18446462603027742720,7,[0,3,2,1,5],false) := Ze (w := 16) stop_B ZiE ZBj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvP : Za true stop_R stop_T (18374966859414961920,7,[5,2,1,4,0],true) := Ze (w := 8) stop_B Zcm ZBn (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvQ : Za true stop_R stop_T (1431655765,7,[3,1,2,4],false) := Ze (w := 0) stop_B Zbn Zln (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvR : Za true stop_R stop_T (6148914689804861440,7,[3,2,1,4],false) := Ze (w := 32) stop_B ZeJ Zqe (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvS : Za true stop_R stop_T (12297641735351828480,6,[3,2,1,5],false) := Ze (w := 17) stop_B ZbH Zlu (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zpg : Za true stop_R stop_T (280375465148160,4,[2,5,1,0],true) := Ze (w := 8) stop_B ZeR ZlA (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zph : Za true stop_R stop_T (723390690314813440,4,[3,1,5],false) := Ze (w := 17) stop_B ZcS Zit (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zpi : Za true stop_R stop_T (4294967295,8,[0,3,1,2,4],false) := Ze (w := 0) stop_B ZiI ZBq (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zpj : Za true stop_R stop_T (18446744069414584320,8,[0,3,2,1,4],false) := Ze (w := 32) stop_B ZiK ZBt (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zpk : Za true stop_R stop_T (2814792717434890,4,[1,4,5],false) := Ze (w := 1) stop_B ZcN Zig (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zpl : Za true stop_R stop_T (2814749767761920,3,[1,5],false) := Ze (w := 17) stop_B ZX Zaa (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zpm : Za true stop_R stop_T (3472328296227680304,7,[4,0,3,5],false) := Ze (w := 4) stop_B Zbz Zol (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zpn : Za true stop_R stop_T (281470681808895,7,[1,0,3,5,2],false) := Ze (w := 0) stop_B ZiM ZBw (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zpo : Za true stop_R stop_T (17294086455919964160,4,[5,1,4,0],true) := Ze (w := 12) stop_B ZeI Zqa (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zpp : Za true stop_R stop_T (11574427654092267680,6,[1,4,3,5],false) := Ze (w := 5) stop_B Zca Zlg (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zpq : Za true stop_R stop_T (1407396358717445,4,[5,1,4],false) := Ze (w := 0) stop_B ZaC ZaY (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zpr : Za true stop_R stop_T (21845,4,[1,3,2],false) := Ze (w := 0) stop_B ZcP Zin (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zps : Za true stop_R stop_T (4278255360,5,[1,2,4,0],true) := Ze (w := 8) stop_B ZiO ZBz (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zpt : Za true stop_R stop_T (18374966855136706560,5,[2,1,4,0],true) := Ze (w := 40) stop_B ZiQ ZBC (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zpu : Za true stop_R stop_T (3458817291183992832,3,[5,4,0],true) := Ze (w := 12) stop_B Zbw Zcw (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zpv : Za true stop_R stop_T (252641280,3,[0,3,1],false) := Ze (w := 16) stop_B Zbw Zcw (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zpw : Za true stop_R stop_T (1407396358389760,3,[1,4],false) := Ze (w := 32) stop_B ZX Zaa (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zpx : Za true stop_R stop_T (281470681743360,5,[1,0,3,2],false) := Ze (w := 32) stop_B ZiS ZBF (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zpy : Za true stop_R stop_T (12297829379609722880,6,[1,4,3,2],false) := Ze (w := 33) stop_B ZcU Zqv (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zpz : Za true stop_R stop_T (263882790727680,3,[5,1,0],true) := Ze (w := 12) stop_B Zbw Zcw (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZpA : Za true stop_R stop_T (3689292520605548544,5,[0,5,3,2],false) := Ze (w := 16) stop_B ZiU ZBI (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZpB : Za true stop_R stop_T (2314850209007403008,3,[3,5],false) := Ze (w := 21) stop_B ZX Zaa (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZpC : Za true stop_R stop_T (1426085120,4,[1,2,4],true) := Ze (w := 8) stop_B Zcf ZdB (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZpD : Za true stop_R stop_T (5787213825698693120,6,[1,3,4],false) := Ze (w := 36) stop_B Zcv ZjB (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZpE : Za true stop_R stop_T (17361641477096079360,7,[0,1,4,3],false) := Ze (w := 36) stop_B Zgh Zod (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZpF : Za true stop_R stop_T (723401728212336640,4,[3,1,4],false) := Ze (w := 33) stop_B ZcS Zit (by decide +kernel)
set_option maxRecDepth 16384 in
def ZlJ : List Zx := [(6148914691236517205,9,[5,3,2,1,4],false),(12297829382473034410,8,[1,4,3,2,5],false),(17361641481138401520,10,[0,1,4,3,5],false),(3689348814741910323,8,[4,0,3,5,2],false),(4222189076152335,6,[0,5,1,4],false),(18446462603027742720,7,[0,3,2,1,5],false),(18374966859414961920,7,[5,2,1,4,0],true),(1431655765,7,[3,1,2,4],false),(6148914689804861440,7,[3,2,1,4],false),(12297641735351828480,6,[3,2,1,5],false),(280375465148160,4,[2,5,1,0],true),(723390690314813440,4,[3,1,5],false),(4294967295,8,[0,3,1,2,4],false),(18446744069414584320,8,[0,3,2,1,4],false),(2814792717434890,4,[1,4,5],false),(2814749767761920,3,[1,5],false),(3472328296227680304,7,[4,0,3,5],false),(281470681808895,7,[1,0,3,5,2],false),(17294086455919964160,4,[5,1,4,0],true),(11574427654092267680,6,[1,4,3,5],false),(1407396358717445,4,[5,1,4],false),(21845,4,[1,3,2],false),(4278255360,5,[1,2,4,0],true),(18374966855136706560,5,[2,1,4,0],true),(3458817291183992832,3,[5,4,0],true),(252641280,3,[0,3,1],false),(1407396358389760,3,[1,4],false),(281470681743360,5,[1,0,3,2],false),(12297829379609722880,6,[1,4,3,2],false),(263882790727680,3,[5,1,0],true),(3689292520605548544,5,[0,5,3,2],false),(2314850209007403008,3,[3,5],false),(1426085120,4,[1,2,4],true),(5787213825698693120,6,[1,3,4],false),(17361641477096079360,7,[0,1,4,3],false),(723401728212336640,4,[3,1,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpG : ∀ p ∈ ZlJ, Za true stop_R stop_T p := by
  intro p hp
  simp only [ZlJ, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ZvJ
  · exact ZvK
  · exact ZvL
  · exact ZvM
  · exact ZvN
  · exact ZvO
  · exact ZvP
  · exact ZvQ
  · exact ZvR
  · exact ZvS
  · exact Zpg
  · exact Zph
  · exact Zpi
  · exact Zpj
  · exact Zpk
  · exact Zpl
  · exact Zpm
  · exact Zpn
  · exact Zpo
  · exact Zpp
  · exact Zpq
  · exact Zpr
  · exact Zps
  · exact Zpt
  · exact Zpu
  · exact Zpv
  · exact Zpw
  · exact Zpx
  · exact Zpy
  · exact Zpz
  · exact ZpA
  · exact ZpB
  · exact ZpC
  · exact ZpD
  · exact ZpE
  · exact ZpF
set_option maxRecDepth 16384 in
def ZBJ : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[(1,0,1)]),(3,[]),(2,[(1,0,1),(1,1,3)]),(0,[(1,1,3)]),(1,[(1,0,2)]),(4,[]),(0,[(0,1,3),(1,1,3)]),(3,[(0,1,2)]),(5,[(1,1,3)]),(1,[(1,0,2),(0,1,5)]),(6,[(1,2,4)]),(7,[(1,0,1),(0,0,1)]),(8,[(0,0,2),(1,0,2)]),(2,[(1,1,3),(1,0,1),(0,3,6)]),(9,[(1,0,2)]),(0,[(1,1,3),(0,3,4)]),(3,[(0,0,1)]),(2,[(1,1,3),(1,0,1),(0,2,6)]),(10,[]),(2,[(1,1,3),(0,1,2),(1,0,6)]),(0,[(0,3,4),(0,1,2),(1,1,3)]),(3,[(0,0,1),(0,2,4)]),(9,[(0,0,1),(1,0,2)]),(11,[]),(12,[(1,0,2),(0,4,5)]),(13,[(1,0,3),(0,4,5)]),(12,[(1,1,2)]),(0,[(0,1,2)]),(1,[(0,2,3),(1,0,2)]),(3,[(0,2,4)]),(12,[(0,1,3),(1,1,2)]),(14,[]),(15,[]),(12,[(1,0,2),(0,1,3)]),(0,[(0,1,2),(1,1,3)]),(13,[(0,1,2),(1,1,3)]),(13,[(1,0,3),(0,1,2)]),(8,[(0,0,1),(1,0,2)]),(7,[(1,0,1),(0,0,2)]),(16,[]),(0,[(1,1,3),(0,2,5)]),(12,[(1,1,2),(0,3,5)]),(7,[(1,0,1),(0,2,4)]),(13,[(1,1,3),(0,2,5)]),(8,[(1,0,2),(0,1,4)]),(0,[(1,1,3),(0,4,5)]),(12,[(1,1,2),(0,4,5)]),(17,[(1,0,1)]),(13,[(1,1,3),(0,4,5)]),(7,[(1,0,1)]),(13,[(1,0,3)]),(13,[(1,1,3)]),(8,[(1,0,2)]),(9,[]),(8,[]),(8,[(0,0,2)]),(7,[(0,0,1)]),(0,[(0,1,3)]),(8,[(0,2,3)]),(8,[(0,2,3),(0,0,1)]),(12,[]),(1,[(0,2,3)]),(0,[(0,1,2),(1,3,5)]),(8,[(0,0,1),(1,2,4)]),(12,[(0,1,3),(1,2,5)]),(7,[(0,0,2),(1,1,4)]),(8,[(0,0,1)]),(12,[(0,1,3)]),(7,[(0,0,2)]),(0,[(0,1,4)]),(0,[(0,1,4),(1,3,5)]),(3,[(0,0,2)]),(12,[(0,1,4),(1,2,5)]),(13,[(0,1,4),(1,3,5)]),(8,[(0,0,3)]),(12,[(0,1,4)]),(7,[]),(2,[(1,0,3)]),(3,[(1,1,2)]),(6,[]),(0,[(0,3,4)]),(0,[(0,1,2),(0,3,4),(1,5,6)]),(12,[(0,1,3),(0,2,4),(1,5,6)]),(18,[]),(13,[(0,1,2),(0,3,4),(1,5,6)]),(12,[(0,2,4),(0,1,3)]),(2,[(1,0,3),(0,1,2)]),(3,[(1,1,2),(0,4,5)]),(19,[]),(12,[(0,2,4)]),(7,[(0,0,2),(0,0,3)]),(8,[(0,0,1),(0,0,3)]),(20,[]),(7,[(0,0,3)]),(2,[(1,0,2)]),(3,[(1,0,1)]),(3,[(1,0,1),(0,3,5)]),(2,[(1,1,3),(1,0,2)]),(6,[(1,3,4)]),(7,[(0,0,2),(1,0,1),(0,3,5)]),(0,[(0,1,2),(1,1,3),(0,4,6)]),(21,[(0,1,2)]),(22,[]),(3,[(0,2,4),(1,0,1)]),(0,[(1,1,3),(0,1,2),(1,4,6)]),(2,[(1,1,3),(1,0,2),(1,2,3)]),(2,[(1,1,3),(1,0,2),(0,4,6)]),(3,[(0,2,4),(1,0,1),(0,3,6)]),(16,[(1,0,1)]),(7,[(1,0,1),(0,2,4),(0,3,4)]),(0,[(1,1,3),(0,2,5),(0,4,5)]),(17,[]),(3,[(1,0,1),(0,2,5)]),(2,[(1,1,3),(1,0,2),(0,5,6)]),(7,[(1,0,1),(0,3,4)]),(8,[(1,0,2),(0,3,4)]),(21,[]),(0,[(0,1,2),(1,3,5),(1,4,5)]),(2,[(1,1,3),(1,2,3),(1,0,2),(0,5,7)]),(7,[(0,0,2),(1,3,4)]),(8,[(0,0,1),(1,3,4)]),(0,[(0,1,2),(1,4,5)]),(8,[(0,0,3),(1,2,4)]),(2,[(1,0,2),(0,3,5),(1,1,6)]),(2,[(1,0,2),(0,4,5)]),(2,[(1,0,4)]),(3,[(1,1,3)]),(2,[(1,1,3),(1,0,4)]),(23,[]),(3,[(0,2,4),(1,1,3)]),(2,[]),(3,[(1,2,3)]),(13,[(0,1,3),(1,4,5)]),(3,[(1,2,3),(0,0,5)]),(3,[(0,0,3),(0,2,4)]),(17,[(0,0,2)]),(3,[(0,0,3),(1,1,5)]),(2,[(0,1,3),(0,2,4)]),(3,[(0,0,3)]),(2,[(0,1,3),(0,2,4),(1,5,6)]),(3,[(1,0,3)]),(2,[(1,1,3),(0,0,5)]),(0,[(1,3,4),(1,1,3)]),(2,[(1,1,3),(0,0,5),(1,1,2)]),(6,[(1,2,3)]),(0,[(1,3,4),(0,1,2),(1,1,3)]),(3,[(0,1,2),(0,2,4)]),(24,[]),(0,[(1,3,4),(1,1,3),(0,2,6)]),(3,[(0,1,2),(0,0,2)]),(8,[(1,2,3)]),(2,[(0,0,1),(1,1,3),(0,0,6),(0,2,6)]),(0,[(1,3,4)]),(0,[(0,1,2),(1,3,4)]),(12,[(0,1,3),(1,2,4)]),(13,[(0,1,2),(1,3,4)]),(2,[(1,1,3),(1,1,2)]),(2,[(1,1,3),(1,1,2),(1,2,3)]),(2,[(1,1,3),(1,2,5)]),(13,[(0,1,2),(2,1,3),(3,4,6)]),(2,[(1,1,3),(0,2,5),(1,1,2)]),(3,[(0,2,4),(0,0,2)]),(3,[(0,2,4),(0,2,3)]),(3,[(0,2,4),(0,0,3),(2,2,6)]),(3,[(3,1,2),(0,2,4)]),(3,[(0,2,4),(2,2,3)]),(25,[]),(3,[(0,0,2),(0,0,3)]),(4,[(3,1,2)]),(2,[(1,1,3),(1,1,2),(0,3,6)]),(26,[]),(27,[]),(2,[(0,2,3),(1,1,5)]),(3,[(0,2,3)]),(12,[(1,2,4)]),(3,[(0,0,3),(2,2,5)]),(3,[(3,1,2)]),(3,[(2,2,3)]),(2,[(1,1,2),(1,1,3),(3,0,6)]),(28,[(1,0,1)]),(2,[(1,1,2),(1,1,3),(3,2,6)]),(2,[(1,1,2),(1,1,3),(3,4,6)]),(2,[(1,1,3),(1,1,4),(0,2,6)]),(28,[]),(2,[(1,1,3)]),(2,[(1,1,3),(0,2,5)]),(17,[(0,2,4)]),(2,[(1,1,3),(3,0,5)]),(29,[]),(3,[(0,2,4),(0,0,5)]),(30,[(0,2,3)]),(16,[(0,0,2)]),(31,[]),(2,[(1,1,3),(1,2,3)]),(16,[(2,2,3)]),(32,[]),(3,[(0,2,4),(0,3,5)]),(2,[(1,1,3),(0,4,5)]),(2,[(1,1,3),(1,2,4)]),(2,[(1,1,3),(3,0,5),(1,4,6)]),(2,[(1,1,3),(3,0,5),(2,4,6)]),(2,[(1,1,3),(3,4,5)]),(16,[(3,1,2)]),(2,[(1,1,3),(3,0,5),(0,4,5)]),(3,[(3,1,2),(0,2,3)]),(2,[(1,1,3),(0,2,4),(1,0,6)]),(2,[(1,1,3),(0,2,4),(1,1,6)]),(2,[(1,1,3),(0,2,4)]),(2,[(1,1,3),(0,2,4),(2,5,6)]),(2,[(1,1,3),(3,2,5)]),(2,[(1,1,3),(3,2,5),(3,4,5)]),(0,[(0,3,4),(1,1,5)]),(2,[(0,0,1),(0,1,2),(1,3,6),(0,0,7)]),(0,[(0,1,2),(0,3,4)]),(0,[(0,1,2),(1,0,5),(0,3,4),(1,5,7)]),(8,[(0,0,1),(0,2,3),(1,4,5)]),(28,[(0,2,3)]),(3,[(0,2,4),(0,1,5)]),(33,[(0,0,2),(1,1,3)]),(3,[(0,2,4),(3,1,5),(0,3,5)]),(2,[(0,3,4),(0,1,2),(1,3,6)]),(2,[(0,0,1),(1,2,3),(0,4,6)]),(2,[(0,3,4)]),(2,[(0,3,4),(1,3,4)]),(2,[(1,3,4),(0,1,2)]),(34,[]),(3,[(1,2,3),(0,4,5)]),(0,[(0,1,2),(1,3,4),(1,0,3)]),(27,[(0,2,3)]),(0,[(0,1,2),(1,3,4),(1,0,3),(0,4,7)]),(8,[(0,0,1),(1,2,3)]),(2,[(1,1,2),(1,1,4),(0,2,6)]),(2,[(1,1,2)]),(0,[(1,3,4),(0,1,2),(1,3,6),(1,4,6)]),(0,[(0,1,2),(1,3,5),(1,3,4)]),(12,[(1,2,4),(0,1,5)]),(2,[(1,1,2),(1,3,4)]),(2,[(1,1,2),(1,3,4),(0,5,6)]),(2,[(1,1,2),(0,2,4)]),(2,[(1,1,2),(0,4,5)]),(35,[]),(34,[(1,2,3)]),(0,[(1,1,4),(1,0,3)]),(0,[(1,0,3),(1,1,4),(0,5,6)]),(8,[(1,0,3)]),(3,[(0,2,4),(0,1,5),(0,0,5)]),(0,[(0,1,2),(1,3,4),(1,5,6)]),(2,[(1,1,3),(1,2,4),(0,5,6)]),(33,[(1,0,1)]),(2,[(0,2,4),(1,3,5)]),(17,[(3,0,2),(0,2,4)]),(17,[(3,0,2)]),(2,[(0,0,1),(0,2,3),(1,1,6),(0,4,7)]),(2,[(0,2,3)]),(0,[(1,1,4)]),(2,[(1,2,3),(0,0,5)]),(2,[(1,2,3)]),(0,[(1,1,4),(0,2,5)]),(2,[(1,2,3),(0,2,4)]),(2,[(1,2,3),(0,4,5)]),(2,[(1,3,4),(0,2,5),(1,1,6)]),(2,[(0,2,4),(1,0,5)]),(2,[(0,2,4)]),(2,[(0,2,4),(1,1,5)]),(2,[(0,2,4),(1,1,5),(0,3,6)]),(2,[(0,2,4),(1,1,5),(0,3,6),(1,3,6)]),(2,[(0,2,4),(1,1,5),(1,3,6)])]
set_option maxRecDepth 16384 in
def ZjR : List Zah := ZBJ.map (ZE true ZlJ)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjY : ∀ x ∈ ZjR, ZcI true stop_R stop_T x := Zs ZpG (by decide +kernel)
set_option maxRecDepth 16384 in
def Znp : List Nat := [1137,1951,2986,2088,3023,3768,1804,2421,2924,1816,908,1113,3819,3047,1171,67,2921,1154,1332,3833,3803,902,2893,3961,7190032,5058688,7721472,11723329,13984978,3994368,15198044,13985628,15156434,12653056,6361216,12987392]
set_option maxRecDepth 16384 in
def ZzG : List Nat := [3990016,3990290,11719488,11719505,11195217,3219584,3990304,15127104,6360096,4122784,3990144,6624466,11465678,9385170,10408512,5047808,8250578,8250318,13055186,13096796,8336594,8319950,12649984,14145372,12916316,6120658,6120398,7185920,11723264,14078464,12849664,3989697,12648576,15135694,15127374,11514830,11203534,9123026,15127040,15127105,11457089,6365312,1646720,11457024,12716544,3989664,5046784,5046848,5046464,14864896,8319168,3594784,14080544,11459104,6357504,7185921,12849728,8251228,12916306,12917760,8378204,3989906,10410496,14103762,10417102,7185938,7185618,2363904,3990162,7288018,10617344,3990017,15151297,5050945,7184577,3989633,6626304,3989889,10408513,3990081,3990273,3203201,5050944,11194945,10146369,2695296,8319169,13746688,14078529,4117057,10408448,11481280,7286976,9306688,3989888,3989632,11481281,7286977]
set_option maxRecDepth 16384 in
def Zl : List (List Nat) := [[7,25,34,33,16,24,12,20,10,85,3,81,104,6,32,1],[55,23,13,31,130,5,22,30,1048705,103,14,4,37,0,28,118],[40,39,149,73,41,51,94,146,172,113,65,190,49,54,194,2],[64,1487,83,68,56,29,152,188,1048706,36,2677,775,47,52,66,72],[3569,9,76,63,4465,75,43,60,3518,74,69,11,1048703,67,1048707,70],[1673,3281,42,2863,100,589,78,1250,44,3755,3632,62,53,1607,654,1048708],[8,17,3504,2269,2402,4228,3332,1678,2588,1874,186,1943,90,1048702,1048709,4659],[353,136,1492,4651,2849,1702,1757,58,4487,45,2455,1793,189,46,2663,3864],[1048700,174,4050,1048710,1048711,91,840,3818,124,4514,121,197,3395,1048699,71,84],[1048717,173,4700,168,1627,3267,143,1048701,2181,2426,140,97,162,1048712,1799,1953],[95,597,122,1995,57,3690,1048698,1771,2691,87,98,3704,61,99,77,2416],[603,101,417,148,1048716,1048723,1048696,1781,1501,3210,170,4473,1506,1048715,1767,175],[583,769,2165,164,198,187,3829,1035,145,2440,1048693,1613,227,1048713,218,115],[1521,213,92,1029,2140,1048704,106,191,107,166,204,242,119,1048689,129,4718],[135,2734,199,1048714,4015,133,3878,217,219,1048694,144,178,4941,4904,1643,1621],[196,4277,1048697,108,1370,102,1048692,1048695,1048731,79,1968,86,1255,1048741,167,2441],[857,157,4479,1048680,1048724,1048688,1048662,1048690,4708,3686,352]]
set_option maxHeartbeats 0 in
lemma ZvT : ZhZ Zj Znp = true := by decide +kernel
lemma capStep {D D' : List Zm} (hD : Zg Zj D) (hs : List Nat) (h : Zeo Zj ZjR D ZzG Znp D' hs = true) : Zg Zj D' := Zju ZvH ZvI ZjY hD ZvT D' hs h
set_option maxRecDepth 16384 in
def Zh : List (List Nat) := [[w0,w1,w4,w2,w3,w6,w5,w7,w8,w9,w10,w12,w11,w13,w14,w16],[w15,w18,w17,w19,w23,w25,w24,w22,w21,w26,w29,w30,w32,w31,w20,w33],[w34,w27,w35,w37,w36,w38,w41,w40,w45,w44,w46,w50,w49,w48,w47,w42],[w54,w53,w56,w59,w60,w62,w66,w64,w65,w67,w70,w69,w68,w61,w72,w78],[w76,w74,w75,w77,w73,w81,w84,w83,w82,w80,w79,w85,w87,w86,w98,w96],[w95,w99,w97,w94,w92,w93,w119,w112,w117,w118,w106,w115,w104,w110,w113,w114],[w111,w116,w109,w108,w105,w91,w107,w131,w130,w133,w129,w132,w128,w148,w143,w144],[w145,w147,w142,w146,w141,w51,w140,w127,w188,w185,w182,w187,w168,w170,w184,w176],[w178,w179,w180,w186,w181,w183,w177,w171,w172,w175,w169,w167,w173,w174,w164,w165],[w166,w231,w236,w235,w225,w159,w230,w232,w227,w233,w234,w228,w219,w226,w218,w221],[w229,w223,w224,w222,w220,w212,w211,w215,w216,w217,w213,w214,0xf000c033c033c033,0x330003003300,0xffffffff54445000,0xaaaaaaaaabbbafff],[0xaaaaabbbabbbabbb,0x3330fff,0xfff03330fff,0x33330000333300,0x33333300003300,0x111055501110555,0xabbbaaaaabbbaaaa,0xabbbabbbaaaaaaaa,0x515055505150555,0x5444500054445000,0xf033f03300330033,0xffffffff54445444,0xffff033303330333,0xffffffff55444444,0xffffffff55445500,0xaaaaaaaaaabbbbbb],[0xaaaaaaaaabbbabbb,0xaaaaaabbaabbaabb,0xaabbaaff00000000,0x333333,0x3330333,0x11111100111111,0x33003300333333,0x111011101110111,0x303033303030333,0x5444544454445444,0x5544444455444444,0x5544550055445500,0x557755ff557755ff,0xfccc0000cccc0000,0xfcccccccf0000000,0xfcccf000cccc0000],[0xffffc000c000c000,0xfffff000fcccf000,0xffffc00000000000,0xffff0000f0c00000,0xfffff0c000000000,0xfffff0c0f0c0f0c0,0xf0f0f0c0f0c0f0c0,0xff33ff3300330033,0xffffcc00ff00cc00,0xffffffff003300ff,0xfeeefaaafeeefaaa,0xfffffffffcccf000,0xf0c0f0c0f000f000,0xfffffffff0c0f0c0,0xf0f0f000f000f000,0xfcfcfcccfcfcfccc],[0xfffffffff0f0f000,0xf0f0f0c0f0f0f0c0,0xffccff00cccc0000,0xffccffccffcc0000,0xffccffccffcccccc,0xffffff00cccccc00,0xffccff0000000000,0xffffffccffffffcc]]
def ZvU : List Zm := Zr Zh 256 6 [0xc08495cb091,0x1e48408189c11,0xc081ab40411,0xc08495cb1]
set_option maxHeartbeats 0 in
lemma ZcC : Zg Zj ZvU := capStep (ZeF Zj) (Zq 269 0 0 (Zb Zl 6 (unW 0xcd0df2e207cdfe7cdfcd0df 2))) (by decide +kernel)
def Zht : List Zm := Zr Zh 256 7 [0xc081964041161,0xd3c0818041161,0xc0815640411e9,0xc081804114249,0xc081804116ab9,0xc082018041169,0xd440818041169,0xc081444041169,0xc085818048825,0xc0858188825,0xc08189d3025,0x8408189c1025,0xc8408189c1025,0xc30b418041025,0xdec0818041025]
set_option maxHeartbeats 0 in
lemma Znq : Zg Zj Zht := capStep ZcC (Zq 269 4 0 (Zb Zl 48 (unW 0x3b4df7c1a0df67f05d301efd301efe7f5bfd301efe7f5259511f520e59525e7f7bc7737e7f0e7cf0df7cf0df915df71111ef777c47cdf7dd 7))) (by decide +kernel)
def Zhu : List Zm := Zr Zh 256 7 [0xd3c0818041025,0xd480818041025,0xc08594c181025,0xc08a458181025,0xc3008581025,0xc085818045425,0xc0858185425,0xc302018041119,0xc302814d041,0xc301500041041,0xc08195c048c41,0xc0834195c8c41,0x8144805b81091,0x74081448041091,0xc084804b24c91]
set_option maxHeartbeats 0 in
lemma Znr : Zg Zj Zhu := capStep ZcC (Zq 269 4 0 (Zb Zl 70 (unW 0xcd0dfa9f2eb1eb1bc3d9e94df3b94df011dbcdfc7cdf112111ef117c112167fe7f733a39dfa11df3e11df37e7f3e11df32e7f722e7f2e7f0e7e7f7e7fdb4dfe7f3f7f5d301efe7fdb4df6bdbcdfe28df277 11))) (by decide +kernel)
def Zhv : List Zm := Zr Zh 256 7 [0x8144804b1b891,0xc08151c04b091,0xc0820180488d5,0xc0820581888d5,0xc08214c1810d5,0xc096c581810d5,0xc3014340411f1,0xc3020b418042d,0xc30143500042d,0xc301500042d,0x74081448042d,0xc0820189d71,0xc0814349d71,0xc0820581804cd,0xc08205818cd]
set_option maxHeartbeats 0 in
lemma Zns : Zg Zj Zhv := capStep ZcC (Zq 269 4 0 (Zb Zl 60 (unW 0xe7f7bc3e7f0e149df90e1935111ef10e149df5149df594111ef3111efe5feb3479df1d60df45f1b94dfb94df11eb0339df870df010eb11b94df870df0167f05b94dfeb0ee7f319dfdbcdf9eb2 10))) (by decide +kernel)
def Zhw : List Zm := Zr Zh 256 7 [0xc281494180521,0xc3014940521,0xc3028143521,0xc09a0180489,0xc08a5a0180411,0xc29a408180411,0xe502808180411,0x1e4308408180411,0xde43008180411,0xc40c2904180411,0xc40c3104180411,0xda408781c0411,0x2bc0814480411,0x1240c3028143411,0xc08144806c1]
set_option maxHeartbeats 0 in
lemma Znt : Zg Zj Zhw := capStep ZcC (Zq 269 4 0 (Zb Zl 72 (unW 0xcf93339df197111efc7cdf5bfe7f0cf0cf3d313d0cf12caf1a11df921df1b921df1b3b28cdf5bf5c28cdfdb5c5a0df71401ef1401ef91401ef751dbcdfc7cdf116111ef7cbc1bc7cbe0df21b94dfb94df9d301ef93339df9bcebbccfcdfeb117c0d 13))) (by decide +kernel)
def Zhx : List Zm := Zr Zh 256 7 [0xc7008141806c5,0xc082058180455,0xc0820581855,0xc084804b24d,0xc0834195c048d,0xc70081418048d,0xcec0818048d,0xc300814dc048d,0xc0834195c8d,0x8144804b1b9,0xc08144804b1b9,0xc08151c1804b1,0xc0814491c04b1,0xc08151c04b1,0x1a80c08144804b1]
set_option maxHeartbeats 0 in
lemma Znu : Zg Zj Zhx := capStep ZcC (Zq 269 4 0 (Zb Zl 80 (unW 0x2eb319dfeb9d301efeb3339df339df0edd0dfdbcdfdbcdfbfcdfebcd0df7d9ebd301ef9319dfdbcdfd301ef0e91319dfdbcdfebdb4df0acdf7d339df3d313dbfcdf11eb339dfaf0df222e3b94dfb94df419dfdbcdf2b94df9229547cdfcd0df339df1bfcdf1e19331f3d2a39dfa11dfe7f8111ef0e3e7f9 15))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZvV : List Zm := ((Zht ++ Zhu) ++ (Zhv ++ (Zhw ++ Zhx)))
set_option maxRecDepth 16384 in
lemma ZP : Zg Zj ZvV := (Zc (Zc Znq Znr) (Zc Zns (Zc Znt Znu)))
def Zhy : List Zm := Zr Zh 256 8 [0xc0814480412c9,0xc0814480410e1,0xc700818041161,0xc7009501c041161,0xc09501c041161,0xc700814180411e9,0xc0814180411e9,0xc0814180412cd,0xc08141c04114249,0xdac081418041141,0xc081418041141,0xc0814781c041141,0xd3c081418041169,0xc081418041169,0xc08203c18041255]
set_option maxHeartbeats 0 in
lemma Znv : Zg Zj Zhy := capStep ZP (Zq 269 75 0 (Zb Zl 147 (unW 0xb2edfc1f7c3611efcd77cdb0d8e0df1c7c23f3611ef56cf31fcdfcf980dffcffcfb2edfcc7c0f7dfcd77ccc0d8e0df77f1c7ca9f75ccfcfcccddbdf0df7c7a2fb2edf5611ef45f61f4611ef5611ef5611ef94611ef76f5611ef0901ef1c95611ef94611ef159b2edfc1f930f1c1e93611ef1599640001ff6cfcb0001ffdccdfc801efb01df0f5dffbcdfc801effbcdfc88df1b1b2611ef2611ef1e1b2611ef5c3b3bcc79540001ff3b70d3b5c5c3e1beb3e5f1380df8c5df7d1611ef127d17d0611effcf11b2edf205df45fe511ef99e5f7c9e511ef90cf0611ef945fbb0001ff19 29))) (by decide +kernel)
def Zhz : List Zm := Zr Zh 256 8 [0xc0818b8048825,0xc280818048825,0xc300818048825,0xc2808781c048825,0xc08781c048825,0xc300818053025,0x81805341025,0xc3008189c1025,0xc081a58041025,0xc083c1d28041025,0xc081974041025,0xc083c1864041025,0xc08a418b8041025,0xc3008b8041025,0xc09a018041025]
set_option maxHeartbeats 0 in
lemma Znw : Zg Zj Zhz := capStep ZP (Zq 269 75 0 (Zb Zl 233 (unW 0x1c7672e057dc0e7003d377561f76bf5561fdb00c0df561f0e761f0761f1c1c0160001ff6a0001ff57bb1cf5e4df77f57506bbb7510df77678860f1cf5e4df77f01fa2f02700b2f267357071df7611ef76b77677f77f7511fdd5a2f61f52595a9f1e595255353dac0df352e3b51cf55cb578fcbcb5cb51b1b31c9df3b3bcb5cb55c5c5a2f61f525db57c595595560fbc0f7dffbcdf52ffbcdfcccc353f6611ef4790df53f6c5c5c9a2f61f79987f987f7c99bb9bbb9f96992556c5c9bc7c0f5df87f787fd8f390dfbbbc6cccc25561f796bf6c6bf7db7850001ff7bc770b0001ff0e737 29))) (by decide +kernel)
def ZhA : List Zm := Zr Zh 256 8 [0xc09f418041025,0xc08205818041025,0xc085818041025,0xc09bc18041025,0xc08383c18041025,0xc09783c18041025,0xc4c083c18041025,0xc28083c18041025,0xc283c18041025,0xc303c18041025,0xc08b418041025,0xc28083818041025,0xc083818041025,0xc2808a418041025,0xc3008a418041025]
set_option maxHeartbeats 0 in
lemma Znx : Zg Zj ZhA := capStep ZP (Zq 269 75 0 (Zb Zl 161 (unW 0x3b53ba2f61f88f6c3b53b88f1c3b6b600c00f5df705bb0cc077f77fcccc3a0df53f67f1c3bbb67bfcb00bbcb9611ef5691f678f591f3cb5cb1b67f9a2f61f70990995659277f77f967f99c0f5df6b76b16f65cc277f77fcc7753f1b9611ef77f9611ef77fcc753f6b3b570c0b2f3b2b2fb2f0578f78fbb3b2f001b1c3b6b761f0c0df00c0dcc9f27005bb3bc01c0df097f61fb40001ffdb0001ff575bb057078611ef767 21))) (by decide +kernel)
def ZhB : List Zm := Zr Zh 256 8 [0xc304c2018041025,0xc28088018041025,0xc090818041025,0xc09c018041025,0x740818041025,0xc28f00818041025,0xc700818041025,0xc40c280818041025,0xfc0c280818041025,0x840818041025,0x30840818041025,0xc30840818041025,0xdc40818041025,0xdf80818041025,0xc40c300818041025]
set_option maxHeartbeats 0 in
lemma Zny : Zg Zj ZhB := capStep ZP (Zq 269 75 0 (Zb Zl 241 (unW 0x51b3ba2f61f3cf6c081df5bfba0001ff189df53b3b5a2f488df3bd611ef6bf00a2f056b5a2f51cf1cfbb5a2f565a2f500e3ba2fa2f6bf07098df3bc611ef796b93b5bb5c0901ef99c69b611ef95a2fa2f61f750001ff5caa0001ffa2f61f525750001ff57c5955c1e596a0001ff55a2f50e3b523b3b57c9253b5c0e5255c0e3b1b59921b55c5850001ffaf4df7c01b3b3cf081df1a0df31f189df6b3b6b7903b70d3b5bb1b061ba611ef1b563f54a0001ff50e3b533b3b5d60df8bf3cb5cb51cf55cb578fcb1c9df3b3b51b1b3cb5cbaf5df1c6bf6bf06bf7c611ef93b07d50001ff76c6c50e73d776b611ef71c6b779063f3b76c6c50e72776a611ef7af5df752cf5c055f0b9f5 33))) (by decide +kernel)
def ZhC : List Zm := Zr Zh 256 8 [0x6c0c300818041025,0xc290418041025,0xc310418041025,0xc304c18041025,0xc302818041025,0xc08a4781c041025,0xc0880781c041025,0xcf008781c041025,0xc082058181025,0xc0858181025,0x81804553425,0xc0818b8045425,0xc280818045425,0xc300818045425,0xc08781c045425]
set_option maxHeartbeats 0 in
lemma Znz : Zg Zj ZhC := capStep ZP (Zq 269 75 0 (Zb Zl 258 (unW 0x3fbcdf4189df53f453f3562df562dfcc53f351b5c5a2f61f735e9f57c595505f0e5189df553f53f6553f2355c535e9f77c20e5189df553f53f6553f2261f736bf6c6bf7db731f7357189df53f561df373d7735353dac0df351cf55cb578fcb55c1b31b5c553f1b3d1b33189df1b5c27dc23f270061f23f2e03bc373bc00dc0e701c0df031f37729f7761f707b40001ff7bcdc0784f379a0df4f7f53faf5dff611effbcdf4db53f53f5a2f006b61f506b56bf90df27c0e5055c5c5a2f500bb05055d9f55568df551b1b5a2f0c0661f70550955db071dfe611ef62251b0c6b6556b76b26a0001ff071dfe611ef62255090001ff3ba2f61f405df6bb2f78f6c 32))) (by decide +kernel)
def ZhD : List Zm := Zr Zh 256 8 [0xd0c08180425,0xc08f4180410e5,0xc4c08180410e5,0xc3008180410e5,0xc0a5ce80410e5,0xc4c08e80410e5,0xc3008e80410e5,0xc08141c041052d1,0xc0814180410517d,0x18008141c0410517d,0x1800838141c04117d,0x18008141c04117d,0xc08141c041052d5,0xc2808141c048851,0x838141c06601051]
set_option maxHeartbeats 0 in
lemma ZnA : Zg Zj ZhD := capStep ZP (Zq 269 75 0 (Zb Zl 136 (unW 0x4ca611efdca71dfe5fdc4711effbdca611efdca611efdf0df3711ef021beb2a2f61f7226b29205f1e260e21beb2eb1e26b22711ef78f2622eb2726b15f3e4df90f0711ef26251beb5a2f61f7256b59505f1e560e51beb5eb52556b59611ef78f5655eb5756b15f3e4df8611ef0711ef5655cbcb57573b3b5cb573b3b5cb570d33b7cb50e71b3 17))) (by decide +kernel)
def ZhE : List Zm := Zr Zh 256 8 [0x8141c06601051,0xc09101418041051,0xc08203c18041051,0xc08203818041051,0xc28082018041051,0xc082018041051,0xc083c1444041051,0x6c0910141c041051,0x1840910141c041051,0x740838141c041051,0xac0838141c041051,0x7408141c041051,0xac08141c041051,0xc09fc38141c0451,0xc09fc141c0451]
set_option maxHeartbeats 0 in
lemma ZnB : Zg Zj ZhE := capStep ZP (Zq 269 75 0 (Zb Zl 51 (unW 0x340f7dfe0f4b5711efed6df24c84ce0f843841cf78fe0f4b4b40e4c40f7dffb018dffbcc700f5df7077fcc1c0053a0df7cc31c34e0f4b 7))) (by decide +kernel)
def ZhF : List Zm := Zr Zh 256 8 [0xc081418041119,0xc0820b418041119,0xc082018041119,0xc08b41444041119,0xc081444041119,0xc08144804112d,0xc0814480412d9,0xc081418048e65,0x124081418041201,0xc081418048e01,0xc2808141804d041,0xc30081404d041,0xc28081418d041,0x814341805b01041,0x8141805b01041]
set_option maxHeartbeats 0 in
lemma ZnC : Zg Zj ZhF := capStep ZP (Zq 269 75 0 (Zb Zl 154 (unW 0xac0df1cf78f1330f151ac0dfa5f21f1b2f3c1fa5f11a9f0e10d15f1120d1c1fc1f9a2f99b2fa5f97cdb17c9215f91af91af0901ef0e911bc7c7cd8f15b2edfc1f921f0af521f9397cfcc1f930f997c30fc1f911fc21f2311eb93e5f1915f3e4df7711ef10cfe8f1f9f111c9df77f70e5f9bf8711ef170a1df7711ef17711ef0cfe8f77a51df7f60dff3fdfcb3778fe3f791f67f690001ffcb76711ef91f78f1c5791f67f3cbcb76711ef78f1c57 22))) (by decide +kernel)
def ZhG : List Zm := Zr Zh 256 8 [0xc28149418041041,0xc08150018041041,0x6c0814dc18041041,0xc08160418041041,0x7408143418041041,0xe081418041041,0x74081418041041,0xc70081418041041,0x84081418041041,0x20c081418041041,0xac081418041041,0xcec0818041041,0xc301494041041,0xc300814dc041041,0xc304c1434041041]
set_option maxHeartbeats 0 in
lemma ZnD : Zg Zj ZhG := capStep ZP (Zq 269 75 0 (Zb Zl 129 (unW 0xc1f550001ff11af1c1fc1fb2fa5fb2fdbc1fc1f990b2f99200d09a711ef61f908f61f61f930fc1f930f9b30f0e9db2930fc1f930f1215130fc1f930f12151a2f30fc1fc1f9c1f1c1f30f12151906cf9a0001ff1c9df8bf11cf78f30f3151b2edf9c1f9fc1c1cfc939ffc98bfa5f21f1af5df6ba2fc1fb2fa5f1cf1b2f405dfa5f1c0af6b890001ff15f0a5f5d16b16f6b11 19))) (by decide +kernel)
def ZhH : List Zm := Zr Zh 256 8 [0xc281494181041,0xc302814341041,0xc083418048e1041,0xc0818048e1041,0xc08141806dc41,0x8143418048db041,0x81418048db041,0xc08141806e041,0xc0814dc18048c41,0xd0c0814180441,0xc081418058891,0xc081448058891,0xc0814058891,0xc08144804b01091,0xc08144954041091]
set_option maxHeartbeats 0 in
lemma ZnE : Zg Zj ZhH := capStep ZP (Zq 269 75 0 (Zb Zl 182 (unW 0xeba2fb2feb5bf1ddcd0df7d7d27debeb9eb9ebe5fcafebdafdaf7ddaf97c8e7dcaf90d996d0df97c97d7d9eb9ebdaf0e9e5f7c997c0e7dcaf9f9f7d99eb9ebe5f7c997c2e7d6c991e1c1f0d6c15139c1fb2fb2f21fdc0dffcdd0dfc1f91fc3151ac0df1cf178f511e31139f21fac0dfa5f21f33d1c1f9139f3151e18611efbc111fdc0af50e11e3a5fbcbd4df915f31f3d131b2fa5f019511ef8b18b0107c11d50001ff7c1ab0001ff6b020e10dc1f18b0d115f6e0df208fb95dfb95df1 24))) (by decide +kernel)
def ZeS : List Zm := Zr Zh 256 8 [0xc081554041091,0xc08151c18041091,0x1a80c081418041091,0xc0814491c041091,0xc08151c041091,0xc0814c848041091,0xc4c081448041091,0x1a80c081448041091,0xa80c081448041091,0x980c081448041091,0xc08141804b091,0xc08144804b091,0xc0814180410d669,0xc0814581810d669,0xc081458191410d5]
set_option maxHeartbeats 0 in
lemma ZlK : Zg Zj ZeS := capStep ZP (Zq 269 75 0 (Zb Zl 131 (unW 0x6bfc9f61f42f1f7f61fdcdcdbc711ef92e5f7c9c711efdb350001ff0e7da9f91993d290e1c711efd711ef9c711ef0e139f9512332115488dfeb1cfeb1eb8c5df7d11ed0df45fa59dfcaf95bfea0001ff350001ffeb7d1069dfa2f2a59dfb2feb5bf245f9a2f4611ef45f2e5fe5f0e98fb2fb2f4611ef7d0e45faa0001ffeb750001ff9eba2f6ba59dfb2feb0cfdb219dc39fa2f6b96b1a59dfb2f1c7c0001ff1a2f4611efb711ef98fb2fb2f4611ef11c1e1 23))) (by decide +kernel)
def ZeT : List Zm := Zr Zh 256 8 [0xc08154c180410d5,0xc082058180410d5,0xc0820180410d5,0xc0814594c1810d5,0xc0820581810d5,0xc081434180411f1,0xc0814180411f1,0xc0868e80412e5,0xc086818041159,0xc081448041159,0xc08203c180410d9,0xc0814480412e9,0xc0820581804102d,0xc28203c1804102d,0xc30203c1804102d]
set_option maxHeartbeats 0 in
lemma ZlL : Zg Zj ZeT := capStep ZP (Zq 269 75 0 (Zb Zl 115 (unW 0x67f61fe8f577f6b77f61f535eb3d3e5f13d15f7d127d7d11590001ff0cf11bb5c90e5f1915f7711ef3e4df7711efbb0cfe8fbb12015f7711ef3e4df7711ef59b18f552015f7711ef3e4df7711ef29b18f22ebc1f149f1178f1c3149fdda5febdb761fe711ef0011fbcdc03dc11f31f61f1f7f0c9f7023fbc1c0561fc9f61fdc2a0001ff011c 17))) (by decide +kernel)
def ZeU : List Zm := Zr Zh 256 8 [0xc0820381804102d,0xc3014349404102d,0xc08205818102d,0x74081418045c2d,0xc08203c1d28042d,0xc08203c1864042d,0xc0814350018042d,0xc08150018042d,0x7408143418042d,0xc08b41418042d,0xc0978203c18042d,0xc4c08203c18042d,0xc0820b418042d,0xc4c086818042d,0x74082018042d]
set_option maxHeartbeats 0 in
lemma ZlM : Zg Zj ZeU := capStep ZP (Zq 269 75 0 (Zb Zl 161 (unW 0x53b1c9df3b3b51b3b3b533b3b5d60df8bf33bcb0e5cbcb5cb5cb51beb5eb91f255bbeb5567f3bbb23f00abfe8fcbcb51b77f77f67f3bbbcb0300cbabfe8f51c9df30f3b51cbcb8bf315f130f18bf3a5f10811ef30f0e1515f1eb3bbbeb0c1fdb1115f0e5f49f0100811efebe8f15f149f23f0a5f15bb77f8860f01f1c9dfbb9df1d60df8d3b1b2eb38a0001ff1eb1e6f1561f7cf0bc3bc30bc33c1f61f0eb1161f577f5 21))) (by decide +kernel)
def ZeV : List Zm := Zr Zh 256 8 [0xc304c2018042d,0xc4c0868e8042d,0xc08b41444042d,0x74081444042d,0x740838141c042d,0x7408681c042d,0xc4c081448042d,0xc304c1434042d,0xc081418049d71,0xc300820180571,0xc300814340571,0xc082018b804cd,0xc2808201804cd,0xc3008201804cd,0xc2808144404cd]
set_option maxHeartbeats 0 in
lemma ZlN : Zg Zj ZeV := capStep ZP (Zq 269 75 0 (Zb Zl 275 (unW 0x2d1f6323ed6df287f23690df6c5c5c9a2f69961f79987f987f7c9bbb9fb9f56c5c6cccc9bc7c0f5df87f787fd8fbb390df561f796bf6c6bf7db7db73bb7c1fc1f1a2f2b511ef7d1961f1b511ef92b2fdb17c0e1921b511ef155c5c5a2f59b511ef61f5b511ef5a9f57c595b511efa511ef0ee8f1e8fe5f111f27c31f17c6c5c151bb05f27c37d17c1b511ef5bb5c1fc1f11001db123fd9f3b2f1e1d9f31af0e131f45f1eb21eb1eb3e5f11960df7d11881beb881b2881b1b2f6ff6f1e8f6f21b44884e4e0f7b882b83130f7df81811ef3e0f7b4b44b11336e1b0fb0f113311b0f7e1f60dfb0f10f3fdf0cb0070dfe8f1beb2eb91f0e23eb225c5c5500bb2cf05055d9fb9fbb55 33))) (by decide +kernel)
def ZeW : List Zm := Zr Zh 256 8 [0xd8c08144404cd,0xc280820781c04cd,0xc0820781c04cd,0xc283c141c04cd,0xc280838141c04cd,0xc081494180521,0xc28081434180521,0xd380814180521,0xc300814340521,0xc280814341921,0xc08144818066d,0xc081448066d,0xc280814498a,0xc2814941804d2,0xc30149404d2]
set_option maxHeartbeats 0 in
lemma ZlO : Zg Zj ZeW := capStep ZP (Zq 269 75 0 (Zb Zl 227 (unW 0xdbebc1fc1f9a2f93e5fa51df9a51dfbcebbc15f99ebeb23f7c0d9bf9bfe5f19bf19bf119bfeb80edf119bf0eeb9eb9eb9eb9ebdaf9bc9e5fcafebdafdaf7ddaf97c97cae7d6c5c1eb05f9929eb9ebe5f7c95d7c97c7d7d17d7d1b2f3bc1bc0dd8fc1fa5f11db11ce0df2115fc1fc1f9a2f990901ef7d9911feb992b2fa5f97cdd17c9215f1af1af0e15c5c11398f0df215f11bc11fd8fbc7c7cd8f1eb96c5c05f9eb3c1fdbeb97deb7d1e5fda0001ff0dbcebbcbb7f0dfebebbb115f14c4c67f64ced6dfcc60fe56df4c60f462dfbcbc0f7df0efbcdf52ffbcdf4790df0f5df2d1fd1f2efedf63ed6dfed5df72811ef22b5fed6df92bcf3fdf 32))) (by decide +kernel)
def ZeX : List Zm := Zr Zh 256 8 [0xc30281434d2,0xc08205818048a,0xc082058188a,0xc0820189d32,0xc0814349d32,0xc08144804b011,0x1c8840814189c12,0xdc80814189c12,0x840820189c12,0xc840820189c12,0x840814349c12,0xc840814349c12,0xd440819640412,0xe140815640412,0xc0821a0180411]
set_option maxHeartbeats 0 in
lemma ZlP : Zg Zj ZeX := capStep ZP (Zq 269 75 0 (Zb Zl 151 (unW 0x7db771c061f70707ea0001ff7bc5ddbbf7cbbcdf7288dfa2fa5f205dfb2f191a2f9299b2f0e192191dba2fa2f961f160001ff95a2f9961f5259599bf9a5f405dfb2fa51df9bf961f405dfb2fa51dfeb3d3e5f13d15f2e17d0e1217d7d117d90a0001ff10ee8f90e193191160001ff90a0001ff50ee8f5e8f59598cf7f8f4a0001ffbcfcf075df61f7bc8cff8f9cf61f8cf7cfa0001ffbe0df1b2fa5f1139bf17cbc1bc7c80edf117c 22))) (by decide +kernel)
def ZeY : List Zm := Zr Zh 256 8 [0xc09a0180411,0xc0aec180411,0x841494180412,0x20c1494180412,0xac1494180412,0x1a80c081448180411,0x20814dc180412,0x2f0081434180411,0xef40814180411,0x1240e700814180411,0x148840814180412,0x1240d380814180411,0xd482814180412,0xc3020b4180412,0xdec0820180412]
set_option maxHeartbeats 0 in
lemma ZlQ : Zg Zj ZeY := capStep ZP (Zq 269 75 0 (Zb Zl 162 (unW 0xdb6af4df0f5df7ccbf2af2cf67f0bd5df61f9bf9bf268df30f6ca2f961fb2f78f30f30f0d2f7f1c0dc1f0d10d5fc1cfc51cbcb9c0df311fc19c0df3a5f13811effc1356cfc115f1e1fc99b2edf098dfc1f806df9b2f098df6c15f1c9b9a59df6c177c1f7b2f77fcf199c1f9b2f9161f61f19a2f961fc1f9c1fb2f91c1f61f561fc1f2e3b21b489df489dfc611ef3e03b3b25bf1e03b3b3235c0035c27dc0e74e0dc3d271e03bc3737003bc 22))) (by decide +kernel)
def ZeZ : List Zm := Zr Zh 256 8 [0xd3c0820180412,0xc40c280820180411,0xd480820180412,0xc40c300820180411,0x2180820180411,0xda408180411,0xc40d0408180411,0xd453c08180412,0xced90180412,0xd3c0814440412,0xc40c280814440411,0x2180814440411,0x2f80838141c0411,0xc29a408141c0411,0xe502808141c0411]
set_option maxHeartbeats 0 in
lemma ZlR : Zg Zj ZeZ := capStep ZP (Zq 269 75 0 (Zb Zl 170 (unW 0xf7f25f1b0df484fba0001ff74a0ffba0f401f2b43313a0f41811ef3a0f44b44bfb3341e3f1337e1e3fe3f11330e1e3f2e134e1b0f3cf84f77227ca5f27c225ff40001ff773b3b7081df4811ef7071df1be611ef1b1b79b9b5bfdb29b1a0df42f1c9df3b73b0e73b3b1b70d73b3b1b72a0001ff70d5a0df3b3b1b5c75c71e5c51e1c59b1c1c3530e1c53d9c0df351ccbcb0e56ccb56ccbcb5cb3b661f3cf6c28f5a2f661f405df6bb2f78f3b63cfeaff80001ff767 23))) (by decide +kernel)
def Zfa : List Zm := Zr Zh 256 8 [0xc40c2904141c0411,0x2fc08681c0411,0xc301435000412,0xc3015000412,0x740814480412,0x840814480412,0xac0814480412,0x1a80c0814480411,0xd480814340412,0x1240c300814340411,0xc700814356412,0xc0820594c1812,0xc0820a4581812,0xc096c581812,0x1240c280814341811]
set_option maxHeartbeats 0 in
lemma ZlS : Zg Zj Zfa := capStep ZP (Zq 269 75 0 (Zb Zl 164 (unW 0xf7f6e0dfa5f790001ff190001ffeb0c1f61f77cdb069df61ffcff60001ff8cf405df61f3bbcdf63fc1f0cf61fb2fa5fe90001ff0901efc1fa2f61f405dfa5f268dfb2f0d0cf945f945f5bfdce5fe5f0cf5bf5bf1caf91a2f7fcffcf1e7b2f9bf7171fcf991a2f45f2c1fc1f992b2f9bf119c1f19bbfdb11c9dfeb3bb9df9bf11d60df11cfeb78febf80001ff1c1fc1f11eb0e5fa51df870dfa51df01011eb1568dfbbf23facfc1f870df0eb49b41b9b449b9b2441b9b29b9b1e43d241b2e49b443d1e43711ef1b66b0001ff3cf 26))) (by decide +kernel)
def Zfb : List Zm := Zr Zh 256 8 [0xc3008205812,0x6c0c3028143412,0xc0838141c0701,0xc081434180705,0xc7008141c0709,0x82018045535,0x81444045535,0x83c141c045535,0xc0819cc0455,0xc082018b80455,0xc280820180455,0xc300820180455,0xc08383c141c0455,0xc283c141c0455,0xc0838141c0455]
set_option maxHeartbeats 0 in
lemma ZlT : Zg Zj Zfb := capStep ZP (Zq 269 75 0 (Zb Zl 251 (unW 0xfb7b401fd3fab53f53f43153f353f0f7df453f344bab1b653f4ed6df53f253f0eb55df453ff56df0e4165df53f453f451b5c5a2f189df653f53f953f53f961ff511ef35e9f57c593e55c189df653f53fcc53f53fcc5350f5dfe9f77c21e5189df53f61ff511ef36bf6c6bf7db7aa0001ff73357221e3189df0e353f1e3b79df9b1b22de3165dfd3f2e42153f253f0e453f01f4b01f1b1b7b6e1339e133111bd1f553f1b5353dac0df355cbcb5cb5cb55c189df1b5c1b31b5cac7b47b2edf63911b7b7c0fdfac4b7b1cfc51cbcb93c1f1b2f193a5f13811ef5811ef5115f1fba0f401f6811ef2b43130f7df435811ef4bfb268dfb2fa5f6b61f5f4dfa7f77cf7cf261f7761f72261f261f77 34))) (by decide +kernel)
def Zfc : List Zm := Zr Zh 256 8 [0xc2808a4141c0455,0xc7008141c0455,0x8681c061f0d,0xc083418048e11,0x8143418048db1,0xc08149418048d,0xc081434dc18048d,0xc0814dc18048d,0xc08801418048d,0xc30081434048d,0xc0814481804b1,0xc08144804b1]
set_option maxHeartbeats 0 in
lemma ZlU : Zg Zj Zfc := capStep ZP (Zq 269 75 0 (Zb Zl 247 (unW 0x10d92129db31f10df9f932e5ff9f7cf9f17cf9f9224ddf97c111f94f0e1b7f27d7d17c942f51f9f29390e1e5f191193e1c1fc1f1a2f33dbf9f190dcdf9811ef993b2fa5f13811ef0e193115f1e1af5df1a811ef2db21f23c1fc1f0e123f21f0d1e151121f9521ff9f921f39c1f11f9c1fc1f1b2fb2f0afdc0dfb2fb2f121f3811ef21f0af55d15f9dc0df9c1fb2fb2fa5f0d1fc21ff9f20d3c1f0dcdf9811ef1f9f0d11b79dfb55df8811ef10d4e15151cbcbac0df311ac0df3a5f13811ef1115f139f21f15f0afdc0af511b2f1a5f13811ef0e115f1cb9cb315f115f42f0c0001ff31e41b1b21e43d27e40e1b21b1bfb7b47b2edf63911b7b7c4fdfac4b7b7b47b53fb55df 33))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZvW : List Zm := ((((Zhy ++ Zhz) ++ (ZhA ++ (ZhB ++ ZhC))) ++ ((ZhD ++ ZhE) ++ (ZhF ++ (ZhG ++ ZhH)))) ++ (((ZeS ++ ZeT) ++ (ZeU ++ (ZeV ++ ZeW))) ++ ((ZeX ++ (ZeY ++ ZeZ)) ++ (Zfa ++ (Zfb ++ Zfc)))))
set_option maxRecDepth 16384 in
lemma ZB : Zg Zj ZvW := (Zc (Zc (Zc (Zc Znv Znw) (Zc Znx (Zc Zny Znz))) (Zc (Zc ZnA ZnB) (Zc ZnC (Zc ZnD ZnE)))) (Zc (Zc (Zc ZlK ZlL) (Zc ZlM (Zc ZlN ZlO))) (Zc (Zc ZlP (Zc ZlQ ZlR)) (Zc ZlS (Zc ZlT ZlU)))))
def ZhI : List Zm := Zr Zh 256 9 [0xc0838141c041311,0xc08143418041315,0xc081418045c10e1,0xc081434180410e1,0xc0820180410e1,0xc0814440410e1,0xc0838141c0410e1,0xc08681c0410e1,0xc7008141c041161,0xdac08141c041141,0xc08141c041141,0xc0838141c041319,0xc08203c141c041255,0xc0818048825,0xc2808141c048825]
set_option maxHeartbeats 0 in
lemma ZnF : Zg Zj ZhI := capStep ZB (Zq 269 312 0 (Zb Zl 461 (unW 0xfb7b6dbddbc49bc86f11fccd8f82f1e60fd8ffafabbdbc6cc60fd8f20e46c5c6c5cdd11f6c5cdd87fb5f87fedbbedbbedbbedbb6c60b61e0bed0bed0e4242fc721efd4f4c401f2b431382f434b4a0ffd1e4ec1dcc44fe0f08fec1dbde0f86fec1dccdd601dfbd82fe0fecec1dec1dcc5af9ffdf601df5af4cbde0fec1dcc4cbd4cbd4cfbbde0f5afec1dccc5f601df601df1d1d4bbd4cbde0f0eec1d44fccdd08f601df601df86f33f82fec1dec9ffdfbdbd4cbd5af1dbdac3c7bcc744f6dbdb1b08f9c01dff01df1bc01df7b708f9ffdf3cac7bbd3c3e1be22dfac1b441beb444c2441b9b24ceb1e4080df245b6df1be421ef2e44c444c1e44cd421ef9e4fb7b401fb721efab431382f44af35b6df40fe421ef44b44b2c33440fd421ef7b4b44b82f411336e1d1fb0f11330e15b6df71fe421ef2e134e171fd421ef8e153b1c3b59b1c3b531c3b5380df3af355b6df3be421efbbcb5bb5edbb5edbbcb5bbbbd421efbb55a1fcbcb5cb5cb5cb51c3b51cbcb3af36d150f13af372f1d621ef5b6df5de421ef135ad5dbbf1f1e15dd421efa1f0e156d50f134f1380df1c3b9b2eb3e01df1eb15b6df17fe421ef121e15bbbbd421efa1f15144f1c2721effc2721ef90d1c1c996d950f0d9972f9a721ef2721effc6cfc6cf1ffcfcd421ef1efcdb1fcfb2721efe0f2721efbd230df44f9721effb1edc82f82fe4f4cdc2721efd4ffba0f8721efa0fe0fa1fa0fa0fc22df4a0f 67))) (by decide +kernel)
def ZhJ : List Zm := Zr Zh 256 9 [0x8141c05341025,0xc081804541025,0xc08141e58041025,0xc0819cc041025,0xc08201d28041025,0xc081d28041025,0xc08141d74041025,0xc08141864041025,0xc08201864041025,0xc081864041025,0xc08144464041025,0xc083c141c64041025,0xc082018b8041025,0xc0818b8041025,0xc081954041025]
set_option maxHeartbeats 0 in
lemma ZnG : Zg Zj ZhJ := capStep ZB (Zq 269 312 0 (Zb Zl 546 (unW 0xe3b7e5df3b9521ef0e090f990001ff90f0e03b3b298f0050f50fe21df0e03b3b3200cb0e036c3b3b21b0ef1df01b001b36c2700d0f750001ff00e4f1ce4f0e0dcc9f27002cf0d21df0e03bc3700cb0e03bcdc0e71c0df0df1df0bcf00ca0001ff377750001ff77d0f70e4f1ce4f02cf0090001ff07c11df7bccb0dc7940001ff070332df376add2b62f11fa73f2d5df01f60e0c3b0f376003308b6b0c373f2d5dfe721ef8b24f60c0611655c6c353cb53bcbcb511f5cb50cb8b6b58b6b0c0c6bcb5bb573fbb5bb2d5dfe721eff721efbb6c6569c05668bcb5665c6dbcb3bcb70e6ed6cbcb08b8b0ccb73f6ed6bb2d5dfe721efbb6c6066cb566363cb3bcb70e600cbcb08b0c6b0ccb73f6bb2d5dfe721efbb620df6606156db7310dffb7b600c04abaaabb10df310df0e4ab4b4b2bfb7b8e02e60f002b01e2b73f3e2b2d5dfe721efb3f2bfb646f00df00f421ef004b4b0e2b67b6db1e080b3f60f0a2b73f2b52f52f2b2d5dfe721efb3ffb6f421eff421ef600e2b21b3e03b0e0421df00c0e07521ef8b6b8b8b6b0e03bc321e0bb08b8b6bdc0b622600232df30b3690f00dd00fb7b0a0c0c7050f26a32babdc0621ef0621ef77a7a623755c6c3536c5c5e9f14f3cb5a9f3b0ecb505f5cb50bb05bbbbcb5edbbcb5edbbcb5edbbcb5edbb6af6c6532f63d0b33e42dfd721ef6643433590001ff1bac0df343d2b33d347b3c7b3c7b3c7b2b73f3e2b92f1e2b41e1b333c3c7b4b4b0e2b 67))) (by decide +kernel)
def ZhK : List Zm := Zr Zh 256 9 [0xc0814f418041025,0xc0820f418041025,0xc08f418041025,0xc086018041025,0xc08c818041025,0xc4c081418041025,0xc28081418041025,0xc30081418041025,0xc083c18041025,0xc08a418041025,0xc4c082018041025,0xc28082018041025,0xc30082018041025,0xc088018041025,0xd040818041025]
set_option maxHeartbeats 0 in
lemma ZnH : Zg Zj ZhK := capStep ZB (Zq 269 312 0 (Zb Zl 629 (unW 0x1c53b751b79b29c507db579b1b056b7a41df570d251bcb5bb7575250c0df212df0b6d52dfb521ef663d0b220b5638f3ba521ef1e3b0d728f3b073b3b25f78cf3b6b70d63f0e3b5c5c7851df3bcb3bbb75c6c5c6c1b3b71b77112df3b1b7670e1b5c71c1b3b990f933f6569c99c5b6f0d9d0f7098b96b7c9cbed9bbc90001ff5e11df9b9fa50001ff9c6990532df591c3bccdb656db31fcc5db590001ffcc907cb3f8b76be90dfcbbb5d11dfcc390df950001ff06cc9c2432df5cccb1b3bcb5c6c5c65642fcb91f5cbfcb0dbcb6bcb6521ef5ededbb92f6ccb691f3cb5cb0e3b9b0e3b9b3b3b190001ffacf9c3b03b9b3b3b42f88f9b3b6b3b7af88f3b3b5c6ccb3bbb3b5c6c5c6c3b3b660b63b1c3b0e0b5c69b1b71c9b3b79b1bdb0d79c0d079b1bdb25f726f23f6b7a8f3a0df9babfdb7cb29fbb70dabfacfabf0b67660b71e0b32f32f0b0b621b3b290f906500c00c50e0d0f0028b26b2909cbed2bb35076f2629915223bcc2656020522028b76b8b6b2cbbb526cf0626b9c152cb1b3bcb5c6c36560cb053cb03cb6bcb3cb6521ef5bb92f6ccb691f91f15cb0e3b9b0e09521ef1e00c0e044f3b3b288f9b2e03b3b32cb2e036c3b3b44f62600b0e00b36271c5e00c0e09b1b2797f2e03bc37cb2e03bc0b6760b00b0032f32f0b3655ccb53bcbcb5e90001ff56c0506c5c57ccb56bcb905bb5bb8c5df5521efd521ef05bb6c5c59cb56bb90cb5bb6c5c50dcb3bcb7665ededcb5ccb6b5ededbb8c5df5521efbb6ccb690cb5cb6c050cb3bcb76050c0c00cb0cb6bf1f55521ef5521ef00d5df5521ef06c9cb6915cb 74))) (by decide +kernel)
def ZhL : List Zm := Zr Zh 256 9 [0xc4c0818041025,0xc280818041025,0xc300818041025,0xc40c0818041025,0xa80c0818041025,0x6c0c0818041025,0xfc0c0818041025,0x980c0818041025,0xc08162044041025,0xc4c081444041025,0xc28081444041025,0xd8c081444041025,0xc280820781c041025,0xc0820781c041025,0xc2808781c041025]
set_option maxHeartbeats 0 in
lemma ZnI : Zg Zj ZhL := capStep ZB (Zq 269 312 0 (Zb Zl 577 (unW 0x8dd8086f28c88c840cc8ba0df32f32f4ccea0001ff88ca2e082fcaddfacaddf4dbccbc3821efcccc03521ef3521efcc808c28cf11df3521ef21bb0f2befdf00c00c286fbc6df02821ef0a0df0020c20c86f09371f22c201efdc0c62991122b0f602022086f1e8b76b6b232612df0626b9c11231bb0f3d1f60230c201efcbcb336b336521ef92f24f3691f27f11323b0f3700c0c00cb0e030cf1fcd7df0d5dfe521ef024f90c6911338f3ba521ef3b1c502e4f1c3b90f521c56b1c1c3b50c0df8c0df2cb573f73fbb553b0e5256c1c561c1c3b51b9b29b56c1c1c25f1ce4f1c3b7e5df3b9521ef0901c1c6b1c1c3b84f7c90cb1cbb1c1c6c3b0e6c06c6c1c1c63b1c1c3b9b98521ef909b6c6c1c1c370001ff1c1c3b1c1c01c1c3bdbdc59f8b1821ef6b8b50f6b50f8b6bcb1c92f92fbb1c1c6c3b1e6c8b6b01c63b1c1c3b9b1b9c7521ef8b9b6c6ccb55c553bcb50cb1c3b53cb56bcb1c3b5380df3af35b6df3b0821efbbcb5bb5edbbcb5bbcb56cb1c3b51b9b3cb5bb1c1c1b1c1c1b3b1c1c03b1c1c3b94fdc01c6b3b1c1c3b141df3cfbc0df3cfcb1cbb1c1c3b3e6cd62df1721ef66212df0b65bf0bdc0b6af6af0b6c61c511f3b11fc90001ff90f50d90d0f060001ff006a0001ff7c0a0df58bbcf6b7cca0001ff57c3c0df905b9fcb5ed550001ffbb542f0e505b9fc5f99c569f8f5990790001ff591c53b42f57bff8f20a0df50297f528b6b8b8b6b6be90df8b6b5390dfcb5bb1e5256bcbfcc056ccf8f5cc9c8b790001ff5cccb5ccf3bcbcb55c5c6c3cb50cbfb0001ff536c5ccb56bcb5960df27f3cb5bb6521efbb5bb592fbb6c5ccb56cb591fe60df3cb5bb 76))) (by decide +kernel)
def ZhM : List Zm := Zr Zh 256 9 [0xc08781c041025,0xc08383c141c041025,0xc09783c141c041025,0xc4c083c141c041025,0xc28083c141c041025,0xc283c141c041025,0xc08b4141c041025,0xc280838141c041025,0xc0838141c041025,0xc2808a4141c041025,0xc280880141c041025,0xc0908141c041025,0x7408141c041025,0xc28f008141c041025,0xc7008141c041025]
set_option maxHeartbeats 0 in
lemma ZnJ : Zg Zj ZhM := capStep ZB (Zq 269 312 0 (Zb Zl 276 (unW 0xa7ba744f600c0041df1b0d0df7b74821ef3c2babbd3c1b061b1b7521efa32dfac1b8190001fff31dff5f4bda12df487b3c7b833c7b833dd1b8bf33c7b8f6f2b38bf31e2b73f3e2b92f2b3c3c7b81bf6f1b1b334b4b0e2bfba7b44f775f75f6070c0d60001ff78b0dff5f3ca2d2d2bab20ffb77277677521ef9b0df2d738f9cf75fb31df74bd912df47b87b690001ff831df48fbd932dffb7ba68a0e00c0731df0082f7002baba0f08ccc0832df4cc8c08db8c4470dffb7bab68a2b0c0dd91f49f2ba270df2b6521ef2bab10fab92f570df2b91f91f30e2b030df68c8c86f331dfcc16f82fa7a8c16f65f688ccc2732df4cc8c8adb7a41b88db6521ef01f44db6521ef01f8ccc8c8cf21df7632df8b7f8e08c8c8caddf8c1e04bc841e048cdccc8cc0ba0df0e032f32fac0001ff4bc 38))) (by decide +kernel)
def ZhN : List Zm := Zr Zh 256 9 [0xc40c2808141c041025,0xc2904141c041025,0x8141c04553425,0xc0818045425,0xc2808141c045425,0xd0c08141c0425,0xc08141c04131d,0xc081c0674e5,0xc08180410e5,0xc08e80410e5,0xc4c08141c0410e5,0xc4c08681c0410e5,0xc0a24141c041279,0xc08141c041279,0xc0838141c0410517d]
set_option maxHeartbeats 0 in
lemma ZnK : Zg Zj ZhN := capStep ZB (Zq 269 312 0 (Zb Zl 430 (unW 0xe0f82f33fa0fdc84c8e0d4f270df84c270df2b0e01e2b73f3e2b92f2bfbd4f4c84c02bd70df0e04b0e2bd4f4c84c2b2b2e082f4c02b73f2b40f40f2b92fd4fd70df00e2b81b1b8ec5821ef84c891f5821ef8e60df31f91f28a5821ef4f521ef4c91f492f4c8691f0e481b1b8ec5821ef84c825821ef8254f228a5821ef46521ef492ffb8691f4b4b49b1b9b1bdbcd8b6b8b6b8b6b9b1bdbcddb05f8b6b0b60b69c8b60b0b69b1b9b1bdbcd8b6b8b6b8b6b9b1bdbcddb05f8b6b0b60b69c8b60b0b64c1b9b1b6d0df4c3e60f4c1b4c4c69f4c60f60f0b60b60b0b660f60f69f0b812f8e0fb12f850f4c1e0fbfb8fb1e040efb12f84c009b0e04b4b9b4fb0e2b47b2b2b77b2b2b473c7b2b2b477db1bfc0df33c7b2b2b472b30d33c3c7b4b4b0e2b4771b1b734ac6dd434386f11f220bf47c42b45b0dfcc0e46461e424b0df2cc129b1b9b1bdd11f9b1bdde9f14fe9fcb351df1bcb05fcbedcbede6adf0b60be42df6f9f0b232df0b4343329f1bac0df343d2b33d32b73f3e2b92f2b4ac1b31b31bac441e1b13f13f1b1b10e31b1bacac1baa0e886fa41df22a8ab12df0621ef0621ef66b0df2cc20e401b3cdc141df3b0dfccf7f6b12df7b0df5b0df 56))) (by decide +kernel)
def ZhO : List Zm := Zr Zh 256 9 [0xc08141c0410517d,0xc0838141c06281051,0xc08141c06281051,0xc0838141c64041051,0xc08141c64041051,0xc08381418041051,0xc081418041051,0xc083994141c041051,0xc0994141c041051,0xc0838f8141c041051,0xc08f8141c041051,0xc08203c141c041051,0xc083910141c041051,0xc0910141c041051,0xc082038141c041051]
set_option maxHeartbeats 0 in
lemma ZnL : Zg Zj ZhO := capStep ZB (Zq 269 312 0 (Zb Zl 224 (unW 0xdd40f81d8c064f0b6f7bfeb08c84fe0f440fe0fe0ffbe0fa0f4c25f82f94fa0fcccc8c42fc5f74c4e0f841e032f032f446821ef6821ef8cd82df7821ef8821ef0e8dffb4bc4b48c32f032f6821efd82df4e0f842e0446821ef6821ef8c46521ef7821ef0e8df92f70f440f4b4b4440f6821ef40f42cd6e0dc3a0df2cd3a0df97f2e03bc3232f1e03bc1cdcb7f2cc3e013bcdc54f2cddda9f2e082fcd31f03bc32fdc00334e0f8440404473fed8dfe721ef4fb040f4b4b44040fed8df4344dbe0f4844040040f40f4334d4f4c443431340f440f84f40f4340f44fc5fe4febe0fdde0f4d0001ff4c81dcc064f07521efdc7521ef440f 31))) (by decide +kernel)
def ZhP : List Zm := Zr Zh 256 9 [0xc09d038141c041051,0xc4c0838141c041051,0xc280838141c041051,0xc7c0838141c041051,0x1800c0838141c041051,0xa80c0838141c041051,0x6c0c0838141c041051,0x1d40c0838141c041051,0xbc0c0838141c041051,0x1840c0838141c041051,0x980c0838141c041051,0xc280820141c041051,0xc0820141c041051,0xc09d0141c041051,0xc4c08141c041051]
set_option maxHeartbeats 0 in
lemma ZnM : Zg Zj ZhP := capStep ZB (Zq 269 312 0 (Zb Zl 137 (unW 0x884fe0f8ec8080388c88c846521ef92ffb84c4b4b44e0f8440404034473f92fd4f40f4b4b4a0fe0f81d81e0db0082f700440fcc40ffb08c02b808c0284f8ceaf38f88c6d8c73fecdb082f40fa0fa0f8cbe5df06821efa0f8c4c6d6821ef82fa0feca0f097fdf8df92fa0f44c82f5b6df44e0fa0f82f2af4cdb88cec808cec40f8c8c3e0001ff88c8c40f4040f4 18))) (by decide +kernel)
def ZhQ : List Zm := Zr Zh 256 9 [0xc2808141c041051,0xc7c08141c041051,0x1800c08141c041051,0xa80c08141c041051,0x6c0c08141c041051,0x1d40c08141c041051,0xbc0c08141c041051,0x1840c08141c041051,0x980c08141c041051,0xc0820b4141c041119,0xc0820141c041119,0xc08141c041119,0xc081418045c112d,0xc0814341804112d,0xc0838141c04112d]
set_option maxHeartbeats 0 in
lemma ZnN : Zg Zj ZhQ := capStep ZB (Zq 269 312 0 (Zb Zl 384 (unW 0xfb7b401f32fe821efab32f32f0e032f032f82f432fd821ef32f04b2cd82dfdcf00e8dfa0f44b0e406af32f6c5c5760906d150f19072f0d621efd82dfdcf05c821efc821efbbf1f0e8df1fc1161106af32f34f22f5621ef176c7667033f170d82dfdcfbb0e8df5717ffd7758f7678470dfeb91f38349f383354f3570dfeb8eb2b349f31e2b10f3e2b92f2bfbebeb891f91f2beb331e2b470df91feb810f891fdd91f311f91f49f270df2b72b10f10f2b92ffb2b2bdda7f10f10f38fe0fa521ef8086d6d0288c88c8873f73f484cfb48eca0f1da0f044fa0f0a0f0dc82f82fe4f4c4821ef440fa0f40fd4fe0ffbfba0f7521efd4f81dbe5dfb821efa821ef2621ef2e0a0f8c7440fbc8cdbfb381da521ef00a821ef06d6d0e4f0a0f8ce4f1d440fbc8ce0ffbfba0f38eca0f1da0f044fa0f0dcdf8df8c1821ef8c4821ef492f92f40fd4f0e0ffbfba0f7521efd4f8440403482f82f8c45b6df40f0821ef43344b4b44cfb4b40f81d8c0a0f0dc08ca0f4c440fdde0fe60001ff65f4c9bf7fdcf7f4cd4ffb89cfe0f8fc8df2621ef9821ef3e088c88cec8ec8840f84fc8df9b82d0001ff848e0f808086f28c88c84bd1d84 54))) (by decide +kernel)
def ZhR : List Zm := Zr Zh 256 9 [0xc0838141c04127d,0xc08143418041321,0xc0814c0041325,0xc08141804104265,0xc08141804104201,0xc0814341804d041,0xc08141804d041,0xc08143418048c1041,0xc081418048c1041,0xc0814341864041041,0xc08141864041041,0xc0814f418041041,0xc08149418041041,0xc081434dc18041041,0xc0814dc18041041]
set_option maxHeartbeats 0 in
lemma ZnO : Zg Zj ZhR := capStep ZB (Zq 269 312 0 (Zb Zl 392 (unW 0x30f9130f8b8b30f096d28f8b6d6d050f50f781df7af50f50f06b98f15df1ffc30f7af1cfcfc98f042df21fc91df97af8b6d50f50f72f21ffcf32df0d9fc30f8b8b0d06dc5f0d98b0d8b050ff80001ff1581dfa8f200d06b72f1c9f15df1f16e0df916f10d1e32df10d130f1100c0f1f918b16bf1f5521ef0d5df5521ef06c06b5d1516d130f0e10100110c0c173f2d5dfe721ef1620df0c05d1510c1000c72f5d2d5df16d14f1db30f0e16b0016b006b15d0e130e15dfc21f511e3115d15d14f72fdd05df1f015df1f133d15dfc21ffc21f9bcfc6d21f11f9bc50ffc21fdddd7cb5f9bcbc5d72fbcdafbc4e5df1f2e5d6cfc21f0d99b5f9daf9bcbc80f5d14f5dfc21f90db5f0e96d950f0d9972f97c5df1f5dfc0e914f5d944f6d930f11ffc99460001ff21f9130f90c97ce90001ff130f5d6d96e0df99560001ff19fc30f90c91891df195d10d2e06d3e0dc7c17c3d1e01bc111e01bc9bdc9191e05b43d19fc21f51cbcb936d150f19372f1d621ef50921ef0921ef1f1f1fcfd0e114f1170f79f401f2b1e082f4d821ef04b4f821ef0e8dfa0f44b4 51))) (by decide +kernel)
def Zfd : List Zm := Zr Zh 256 9 [0xc4c08143418041041,0xc2808143418041041,0x1240c08143418041041,0xa80c08143418041041,0x6c0c08143418041041,0x980c08143418041041,0xc08168018041041,0xc08f81418041041,0xc08801418041041,0xe70081418041041,0xc4c081418041041,0xc28081418041041,0xc30081418041041,0xd38081418041041,0xc7c081418041041]
set_option maxHeartbeats 0 in
lemma ZlV : Zg Zj Zfd := capStep ZB (Zq 269 312 0 (Zb Zl 283 (unW 0x1db30f199821ef6d18b16b915d119b6b9101511600001ff30f110c6d915d11bf0001ff9121511dd30f190f00c2e018b16b19915d0e1076f6b910151130f106d101018b16b8b1e16cf09121511500001ff30f121f106d10116b27f16521ef92f6c193151130f0d6b01016d6b0106b10d116f0001ff90e215138ffca521ef242f30f906d6d190f60001ff6b0d30f21f810001ff30f15d8d1c0d0d440001ff30f0d30f0d142df10d130f116af32f6d18b16b9d82df7821ef8821ef0e8df6c6b90151130f0e10c6d9fc35d15138f1db8c0df6d90f50f72f73ffc1fc0dd8b059f50f72f92ffcfc0af121f3af6d50f72f5b6df5d0e1030ffcbc0df6d50f50f72ffc9dc5bff7f0af1033f8b07c8be90df1cbf131f1370001ff27ff1f391df172f5d1 36))) (by decide +kernel)
def Zfe : List Zm := Zr Zh 256 9 [0x1240c081418041041,0xa80c081418041041,0x6c0c081418041041,0xfc0c081418041041,0x22c0c081418041041,0xbc0c081418041041,0x980c081418041041,0xc30081434041041,0xc08143418641041,0xc28081434181041,0xc08143418048c41,0xc081418048c41,0xc08144818041091,0xc081418041091,0xc081448041091]
set_option maxHeartbeats 0 in
lemma ZlW : Zg Zj Zfe := capStep ZB (Zq 269 312 0 (Zb Zl 490 (unW 0x42fcd9db9cd9db25f91521efcd1e8b34f8b6b8b8b6b8b8b6b1521ef8b6bdd7d29f7d97d9dbf91df7d7d8b6b8f0001ffaa1df90d96b9c9c8b6b1d0001ff5c0001ff55f23f7d1cd9212923f111521ef18b6b2521ef16b8b8b6b1521ef8b6b17d0e1217d116b1cb7f9196b9c26b16b80f129f17d9dd1cd1e8b942f9cd34f0e8b6b8b6b1c10001ff97d97df30001ff9c6b342df1910d931396d0e10af7c17c14f9391131f0af0e1890001ff30e15d39f0afdd911160001ff9f9f913f34b0df3f9f911931f10d14f9936d950f19372f17c31fdd0e5df1f10af91994b0df39f9f990e150f001011f10de90df6d72f10a7f0e1281df0d1f1f922df0128b1e10c6d150f10e0100112d5df5d5d172ffc0c8b00e16d6d990f0c0db8b98b54f0d99050f72f96bdd17c90f1f9290001ff181df91af1260001ff6b990242df1938ffca521ef1016d6d0e4f6d90f16b8c0df173f73f1191c215110dd4adfb821efa821ef96dfc6b915dfc6af6b91c1cfc039f39197ffc0dfc0c44f6d915dfc5dfc30f1c1cfc939ffc910de4f00c9521effe5df09521effc6b915dfc6b30f1c1cfc039f1910dfc044ffc0fc06d59f8b1821ef50f8b50f192f92f5dfc50f030f1c1cfc9c39ffc0af0e1016d6d06d16b3af5b6df5d1921ef130e15121f1c315110d0d6b0fc0fc6b6d6d0fc6d06bfcbc0df15de71dffc9602df6e0df9bdcf7fdcdcf7f39ffc0af6c 64))) (by decide +kernel)
def Zff : List Zm := Zr Zh 256 9 [0xc081458180410d5,0xc0814180410d5,0xc0814581810d5,0xc08201444041285,0xc081444041285,0xc081418045c1159,0xc08143418041159,0xc08201418041159,0xc082018041159,0xc081434180410d9,0xc082014180410d9,0xc0820180410d9,0xc082014440410d9,0xc0814440410d9,0xc08203c141c0410d9]
set_option maxHeartbeats 0 in
lemma ZlX : Zg Zj Zff := capStep ZB (Zq 269 312 0 (Zb Zl 460 (unW 0x66a2a9fa0921ef116362e10c4d0c8b6b16b0c6b0e0c1e160e10c16be3f1e162e16b6d1f6260e0c8b8b3921ef0c60921ef0921ef38be3f616355c65c6dd6c3538b8b6b58b6b0c0c6b5bb5bb60921efbb5bb0cbbbb1ccb0e565cb5bbbb6b6320df6263638b8b6b0c60921ef0921efbb6bbbb1c6565bb620df320df510e0c4d6d1fc8b110e0c8b72f1d621ef50921ef0921efbbf1f0c1fcbb51155c6c5c50d6c5c0506c5c57c905bb5bb55921efbb58c5dfdcfbb05bb1ccb0e5bb5bbbbcb5006c5c526c0500b3f4af0f1f55921ef5921efbb5dcfdcf00d5dfdcf01cbb5bb0bb06c5c51cb090f1f01f1f50f19072f0d621efdcf54921ef4921efbbf1f0d5dfdcf01fcbb5110134f17cf1f6c5c11f27c084f17c0dcf0d5dfdcfbb5bb17ffdbb150e19e024fd1f1100f1f001e10cd7df000d5dfdcf0011e3f1e10010110024fd1f1220cb00b3f4af3921eff1f12921ef2921ef3cd7df0d5dfdcf0e3f313301cd1e0dc11f1cdcd84f0e06d0d0fb621ef3e01bc11001bcbc00dcdc54f1cd2e011bc1cd2e06d1e0dcc9f1cdcd33f2e01bc111e01bcbc1cdcc5f1cd3e011bcdc23f1cddb0dd06dd0fb621ef0e0dc25f1cd31f03b1df0e01bc1bcdc001 55))) (by decide +kernel)
def Zfg : List Zm := Zr Zh 256 9 [0xc083c141c0410d9,0xc0838141c0410d9,0xc0814341810d9,0xc08143418041329,0xc0838141c04132d,0xc08681c041331,0xc0820180411d9,0xc0814440411d9,0xc083c141c0411d9,0xc082018b804102d,0xc081434941804102d,0xc0814941804102d,0xc0814581804102d,0xc0814481804102d,0xc0820601804102d]
set_option maxHeartbeats 0 in
lemma ZlY : Zg Zj Zfg := capStep ZB (Zq 269 312 0 (Zb Zl 453 (unW 0x1c000c031f0bc332f0bcb05003bc32f332fbb01c3b018b68b4dcaf0e134f18b0c6b8b6b7d125bb7dbb17d0e17dbb115111c3b510c0c25f06dd0fc621ef00c0dceb1133f054f0e0bc10115bb01e1bcbb11511eb11c3b8b6eb06dd0fc621ef18beb1034f1a8f010bbeb1fd2115bb11ebfdbb51a8f8b11f8b1072feb0e1d0fc621ef0e4f1ce4f033f0720001ff0bc3bc0cb0503bc3bb01bfb7bc2f7921ef644642132f232f0e432f10f01f4b01f4bab2201f65f230df01f01fab4b116362e161124fd1f11630e171f1e1634e194fe3f2e162e1655c6af65c632f0b6c3536c5c5e9f14f35edbbcb5bb6ededbbbb5edbbcb5bbbbf1ccbcb0e5cb5cb564460b649b24460b29b1b44640bf241b1e4669f0b0e43d1e442f9b6e46d4f4c401f2b431382f44af340f44b44b43349cfa0f44fc21f51cbcb14f36d150f114f372f10721ef5d1355d5d1f1f1e1402dffc11f1f0e13311fc21f110e0c16d8e1782df6921efbb172f1150f3e1bb3e1fb7ba01fa44d138c434b2c4a0ffd2c4b41dfb7b6a4a4fd4d1244ac83dffd4b2c01f230dffd01f4b01f 51))) (by decide +kernel)
def Zfh : List Zm := Zr Zh 256 9 [0xc083c141804102d,0xc0838141804102d,0xd90141804102d,0xc08203c1804102d,0xc08681804102d,0xc2808201804102d,0xc3008201804102d,0xc0814e804102d,0xc0868e804102d,0xc083c144404102d,0xc0820c004102d,0xc28203c141c04102d,0xc283c141c04102d,0xc082038141c04102d,0xc08144804102d]
set_option maxHeartbeats 0 in
lemma ZlZ : Zg Zj Zfh := capStep ZB (Zq 269 312 0 (Zb Zl 458 (unW 0x1ebcaf212cafeb1eb8b8b4d8b34f8b6b8b16b8b8b6b8b6b17d7d990001ff0e17d217d7d8b16b7d7d0e1217d54f18b6b3921ef0ddb3f40f2b42b030df64fd86f2ab47df4c8fd42244cfd462e60001ffab3f4c48460b8fd49b0802a7df68b09b1b843d041b488460b44000e49b448460e40441be3fb0f68b0b6020c02206b1b2fd1211e2070dffd212eb60b60b9b0e28b6b8b6b8b66b8b6b21beb190001ff2260b0b205f28b8b6b9beb0e260b0e28b6b117e04d08b6b16b8b1e01bc1e13e0116bbc1e11e016b55c3b590f69cacfd0fc621ef058b56b53db9f5bb5bbf80001ff55b9f05b9fbbcb2e53b6dd2af505b3f8b56b2390dfcb55bb5390df25390dfbbcb1e5eb60b60b9b2528b6b56b0c66b8b6b51bebe80001ff5560b0b505f28b56b9beb0e560b5258b6b67f61c3bdb9c023ff8fbbabfdbfd32f0bcb33f5bbabf33fabffd32f0b32fbb5515e08b6b56b8b0072f0d621ef005bc11553e0156bbc155151e016b1c3b520ca9f0c000c082f21c1df4af0bc3135bb32f003bcbb13532f67f1c3b68b0b6022020bb0babf2fd125bb32f0e2abffdbb532f 51))) (by decide +kernel)
def Zfi : List Zm := Zr Zh 256 9 [0xc3008143404102d,0xc08145818102d,0x7408141c04a02d,0xc4c081418045c2d,0x7408141c045c2d,0xc08201d28042d,0xc0814341864042d,0xc0820141864042d,0xc08201864042d,0xc0820144464042d,0xc08144464042d,0xc08203c141c64042d,0xc083c141c64042d,0xc0838141c64042d,0xc4c08143418042d]
set_option maxHeartbeats 0 in
lemma Zma : Zg Zj Zfi := capStep ZB (Zq 269 312 0 (Zb Zl 525 (unW 0xdb30f121f06c5c5db1acf51cbcb27f36df1f0190001ff1150f1e127f372f1d621ef5d1bb115f1f1fb7ba01fa44d13e0f8fd4b44b2c008c4d821ef340f2c4b44b41dfb7b6a4a4fd4d12030df8fd4b01f4b01f2244ac83df10ffd2c4b01f66a2db10f2b11facaddf01f116362e10c4d0c1b0f1e16011018b6b16b0c6b0e0c71f1e160e16b116b6d1f6260e0cb0f3600300308b8bcaddfd821ef9921ef0c71f6161355c65c6db6c35353bcbcb556edcb50cb8b8b6b58b6b0c0c6bedbb5bb56cb5bb56bbbbb6b6320df6263633bcb600ad600cb08b8be3fdfd821ef6b0ced616565bb620df320df510e0c4d6d130f105001001fc8b110e0c8b72f18921ef5dbb115f1f11fb7b67b6db1e0153df2e082e060fb3f1e60f0e02bb3f052f2e2b4b2b4b2e2bb3f2b2b85ba4f282a4f186badf12f60001ff18aadfa4fe6f5b8f6f2f6f19da4f7be6f190001ff1bf6ff6f3213f13ff6ff6f11a4f5b48424145b47b5b4b4eafe6f1eb20e134f11960df6c5cb7f2eb3a7f1eb1ebbbbb527b6af37b0e37b33153df0e38aadfc3f7b22b3f4af3921ef3b43df33c3f37b7b82e313c3f0e7b37b37b37b37b7b4b3111e0dceb11db0e06d0d0fc621ef2e01bc1e10e00e10e0bc1e1000e1006d6d190f0c08b18bd0fc621efb60001ff3d050f72f1d621ef0e13d01aff1f17d1df1101af0e11aff1f1f1f0e1 62))) (by decide +kernel)
def Zfj : List Zm := Zr Zh 256 9 [0xc4c08201418042d,0x74081418042d,0xc304c1418042d,0xc4c082018042d,0xc4c08201444042d,0xc4c081444042d,0x740814601c042d,0xc083994141c042d,0xc0978203c141c042d,0xc4c08203c141c042d,0xc0820b4141c042d,0xc08b4141c042d,0xc09d038141c042d,0xc4c0838141c042d,0xc0a24141c042d]
set_option maxHeartbeats 0 in
lemma Zmb : Zg Zj Zfj := capStep ZB (Zq 269 312 0 (Zb Zl 453 (unW 0x84cd4f7b4c884c1e02b4b2b9e0d4f82f270df84c270df2b4af1e040fae2b8afe0f8ecfb7b4b4b1e80ab8031382f0e84af340f82c4b44be0f8fdd4f4c401f02b404031382f44af340f444b44b8470dfebeb7beb2c810f91f3832b4b2b49f38349f033b7f3570dfeb8eb1e2b349f310f2b2bfd7e2b470df91feb810f7bab82b91f33f91f30db91f49f2bb3f4af3921ef10ffd1e2b1b10f0e82dbb3f01f410f442cbfb3f01f70f79f401fe0f84b44b42b3e082f444af4af040f44b44b8233a921ef89d37b33181331331137fe0f8233db1e3137f3484347b34b414341dbb0f0e1d1f133103e101c201ef2e124fd1f2e1331171f9e11bb0f3d1f24fd1f131f391f12020c201efcbcb33b3f4af3921ef71f331315dd3bcbcb55c5c6c5c5dbcb554f6c350cba9f536c5ccb5cb5960df27f3edbb55bbbb5bbcb5bb5bb5541f5c11511500153351500e15010176ff4f511517bf33a7f11b70df15bb515515151513b6aff0f3b13f0f0e1f0f3b1f8f84f1b311f1f0f5c0e130e15c11b3bcb5c6c5c5ac1dfcb91f526c350cb05303cbb3f4af3edbbbb1cb5bb5 51))) (by decide +kernel)
def Zfk : List Zm := Zr Zh 256 9 [0xc4c0868141c042d,0x740820141c042d,0xc4c08681c042d,0xc08143418642d,0xc08141c059a31,0xc0814c00631,0xc300814180571,0xc08201804cd,0xc08144404cd,0xc083c141c04cd,0xc280820141c04cd,0xc08681c0735,0xc081434180521,0xc08144818058a,0xc081448058a]
set_option maxHeartbeats 0 in
lemma Zmc : Zg Zj Zfk := capStep ZB (Zq 269 312 0 (Zb Zl 577 (unW 0xdb530001ff11f7debeb9eb9eb9eb9ebdaf9bc934fcafeb22fdc0001ffdafdaf7ddaf97c97c8e7d530001ff931f7d6c5c1eb05f9929eb9eb34f22f17c95d7c97c2e7dfc21ffc21f9bc6cfc5c21fdd9c5f0dededb5f9bc9fc6d21f11f9bc50ffc21f31fdd7cb5f9bcbc72fbcdafbc7e5df1f1e5d4c1b60b60b9b1b6d0df4c60b0b5e60f4c1b4c4c69f0b4c69f60f60ffb7bcc4c64640fdbcc4db4ccc6dbddbc49bc86fd8fddcc2b6fccd8f82f0e60fb3f4af60fd8fabfaf4eb1b7fbeb7b760b66760f0b60f635f7570dfeb4c7b5f4cbc760b0b570dfeb31f4c740f4c60f760b990df790df1e10f72c10f2b762e10f24fd1f6d1f60b24fd1fdbbc6ad0b24fd1fdb87f60bb5fbc1e71f62e71f6c5c65c60b6c5cdd11f6c5c42f87fb5f87fbbedbb0eedbbedbbed1541f5c1190f5122152158421ef0e1d0f18421ef176ff4f1511f115111f2233f0e151558421ef515151585b62829b1812a7df6ad19b1b85b0b623d15b48464145b485b628fd29b181153df60b134f9b1b85b0b60b62b43df7c1fb9b7b1b8862f5b0b60b652f23d7c115b48464145b442c5b44113311fc21f110e0c16d7e1011000e100115d3e1bb1e172f11842f1b0e8ec891feb84c0e8e60df28e60df0e891f23f206f06f4e806f24c441e84e487b3c3c7b7b884c1b3c7b8833c7b8313f1b42f1b133db1b8bf33c7b8f6fb3f4af3921ef38bf33c3e2b4b2b4b4e2b1b1b8ecfb7b4b10f891f8891f284c8288221212ec1df228ab8824c82c4b44b44 69))) (by decide +kernel)
def Zfl : List Zm := Zr Zh 256 9 [0xc0814941804d2,0xc280814341804d2,0xd3808141804d2,0xc3008143404d2,0xc2808143418d2,0xc082018b8048a,0xc28082018048a,0xc30082018048a,0xc28081444048a,0xd8c081444048a,0xc280820781c048a,0xc0820781c048a,0xc283c141c048a,0xc280838141c048a,0xc081418049d32]
set_option maxHeartbeats 0 in
lemma Zmd : Zg Zj Zfl := capStep ZB (Zq 269 312 0 (Zb Zl 307 (unW 0x760001ff10efd1fd34f22f5111f27c2f1df17c6c5c151bb05f27c37d17c1155bb200001ffdb4c4c2e1df4c67f64cfd86fcc0e22f60f22fb47df4c021dfcc1e1dfbca1f460f153dfbcbc82f0ecaddf52fcaddff11dfdb4790dfb3fdbbc2d1fd1f2befdf63d56df86fbc6df732258f58fb5f86f58f9271f271fc201efed1df690df2d1f63d56df2386f282f22f787fb8f2271fe11df9dd1dfb9f6c5c5c990fa1fd56dfd56df69d56df9d0f79987f987f7c99bb9bbb9fd11dfcccd1df390df6c5ca1fd56dfd56df6ccd56dfcc9bc7cb3f87f787fd8f390dfbbc11df7b60001ffbca1fd56dfd0f79e4f6ce4f7db7de0001ff7bc7a10001ff0db6fce0df50f382fbc1bc22f10dd8fb8f6d72f11de0001ff0e10df1fa10001ff9b6f1af6d6d990f99d711ef7d9911feb99250f72f97c26f17c92f1f91af91af6e0001ff8f0df15c5c1139b8f9f1f1b10001ff7bf1bc26fd8fbc7c7cd8f1cbfebeb96c5c05f9eb36ddbeb97deb7d134f22f1ce1df0d58fbcebbcbb58f58f7f0df0eebbbf1feb 48))) (by decide +kernel)
def Zfm : List Zm := Zr Zh 256 9 [0xc300820180532,0xc300814340532,0xc082018045411,0xc081444045411,0xc083c141c045411,0xc08681c061c11,0xc0838141c062811,0xc08143418048c11,0xcec081805dc12,0x74081418045c12,0x84081418045c12,0xac081418045c12,0x84081418049c12,0xc84081418049c12,0xc300820189c12]
set_option maxHeartbeats 0 in
lemma Zme : Zg Zj Zfm := capStep ZB (Zq 269 312 0 (Zb Zl 432 (unW 0x321df95511f84f590f59c9d0f5259554f0e5990f90f7cd0f74adf23f22f23f33f76f3b76f6b1eb45f190f7c2d0f1123f22f5123f27c2af17c760001ff3b15111b27c211f17c1158f51190f7a1fa1f7750f22f717e6f76677db1771a1f57190fe6f26d6d150f22f517c6de6f3b1b2eb2cd0001ff1eb1151520001ff16af8aadf22f51d60df8d3b1b2eb328f1eb1173f92f573f73f1227c72f27c9b3bab0001ff2270e2fc21f51cbcb14f36d150f114f372f10721ef1e1f1f115d0e131155d5d1f1f1f1f1e15dd4f4c401f2b431382f430e440f44b44b4330e460b649b24460b29b1b44640bf2be41b2e46669f0b1e43d0e4e9f41bfb7bc2f7921ef644642132f232f0e432f0e01f4bab01f10f01f44b01f4bab7ab01f201f201f10f116362e161124fd1f11635e164e171f2e16634e171f155c6af65c632f0b6c3536c5c5e9f14f3cb5cbcb55bbbb5bb5bbcb5edbbcb5edbb66ededbbbbcb5edbbcb5edbb98cf16d6d190f227d19d0f199250f2f1df17c0e192191121df98cf555c5c590f599d0f5251f1df57c5959 49))) (by decide +kernel)
def Zfn : List Zm := Zr Zh 256 9 [0xc300814349c12,0xc081458191412,0xc08203c1d280412,0xc082019740412,0xc08203c18640412,0xc0820a418b80412,0xc096c18b80412,0xc300820b80412,0xc70081419640412,0xc081449540412,0xc0821f4180412,0xc0868f4180412,0xc0815bf38180412,0xc28143494180412,0xc281494180412]
set_option maxHeartbeats 0 in
lemma Zmf : Zg Zj Zfn := capStep ZB (Zq 269 312 0 (Zb Zl 246 (unW 0x1eb7cd6d16bcd6b6e0df22f16f716f22f122f22f6b122ffd886df22f910001ff116f6b16f6b1ce1df171b98f150f050f92ff10001ff9ab1df0e5eb5fc6df7fc6df69c2056bf1f90d5df25800001ff75fdfd57675bb0fd5757072db820001ff111c6deb090f190f734f22f1198f6d50f50f98f6b1eb1111fbcf63f522df3b921df7c621ef5d0f77d0f7e4f55d0fdd00c0df5d0f77eb6dd0f79e4f1ce4f70822df7c9f7eb7821dfd4adfd0f1c1c0722dfa1f721dfeaf6c1df09ffd32f57bb73f73f2d5dfdb7bb0efd5767506bbb7bb7510df7521df9cf09f8860fb3f73f73f2d5df900001ffeb59f1ce4f896dfc9f6dd0feb7c170b0001ff7eb085f01eb1bc9172f11f94f190f72f2272f6b9950f0019072f2f1df0e191 35))) (by decide +kernel)
def Zfo : List Zm := Zr Zh 256 9 [0xc301494180412,0xd381494180412,0xc7c1494180412,0xc08143500180412,0xc081500180412,0xc0814594c180412,0xc08173c180412,0xc082058180412,0xc0814491c180412,0xc081740180412,0x6c081434dc180412,0x22c0814dc180412,0xc0821bc180412,0xc08143604180412,0xc081604180412]
set_option maxHeartbeats 0 in
lemma Zmg : Zg Zj Zfo := capStep ZB (Zq 269 312 0 (Zb Zl 324 (unW 0x138ffc11c3b5766eb0e4f6d90f190f6b6d6d050f19f0df50f50f06b1fd573f73fbbf1fad0001ff38f9f0df6b90f6d50f72ffc73fe21df1b5c6b3b570c050f3b250f50f05c592f92fbb350f2721ef2721effccf0001fffceb3b30f44fd79df6dc7f9c7f50fc7fc7fd79dffc6cf1f88adf360001fffc3b50f59f72f5c116b3b90f090f766eb0fe5df0cf4221ef6d6beb6b034f22f1198f50f50f06b6d573f73fbb17f0001ff9eb90f6b96b174adf22f50f5cdbc21dfdbf8ff40001ff1c3b6b7d0f0c0df00c0dcc9f2700db0001ff5bb3bcebe4f0e4f3b6b766eb06dd0feb7c6b059feb4221ef896dfc9f0eb06b5bbc00001ffdc3bc9fd0fdcee0001ff0eb1acfeba20001ff1eb1c3bbb766eb06de12df11f1ff1f6b034f149f58f010bb58f58f118c6df1fd5bbebbbf1f192ff40001ffacfa20001ff49f6bc90001fff1f072f8c6dfeb5d1dbeb0e706d734f0e7fd7fd09f1dbeb1796d950f922f122f22fd0ffd1fdd0f886df1ff1dfeb1790f90d0f19d0fd0f034f190109d0ffd1fd5d0f1 48))) (by decide +kernel)
def Zfp : List Zm := Zr Zh 256 9 [0xe081434180412,0x74081434180412,0xc70081434180412,0x84081434180412,0x20c081434180412,0xac081434180412,0x1240c081434180411,0xcec0834180412,0xc70081550180412,0xc283c14180412,0xc303c14180412,0xc08b414180412,0xc08391014180412,0xc0a8814180412,0xd908014180412]
set_option maxHeartbeats 0 in
lemma Zmh : Zg Zj Zfp := capStep ZB (Zq 269 312 0 (Zb Zl 349 (unW 0x112412df85f2011063f6b63f72f163f1e15179f03b6b6a1feb679f607c9c006b1b5bb32fccfdc3bcc82f3c20001ffebab0001ffcb67f1c3bbb6a1f56cb603cb00bbcb58fcb8c6df7fd5691f6592f21b67f290fa1f09f5690d0f702099fd2fd532f267fa1f09f56cc220e22f6bcc22f2fd32f1bb8f800001ff921f30f30f3b3b30f66992cd796d950f99272f27c30f25c21f5cf1f20d0efc1c1cfcfc460001ff6e0df1c1cbc0dff7f6dfc6d25f0e50ffc922dfbc0dff7f72ff7f0721ef1fc6cfc6cf1ffce00001ff9130fa1f30f3b53f0001ff7966926d150f19272f11a1f55c21f1f1f1e00001ff9130f30f3b53f0001ff193b3b926d150f19272f1155c21f1f1f1e00001ff9190f30f30f3b53f0001ff193b3b9230f6d16d50f1921e155c21f116d1db93b30f0cd3b00d63f5cdd040001fffb0001ff16af30f3b51cbcb8bf3f1f130f18bf372f0e173f55c21f1f1f192f700001ff9fc44f91c302dffc9971c7996d950f0d9972f97cfcfc6cfc6cf1ffc 47))) (by decide +kernel)
def Zfq : List Zm := Zr Zh 256 9 [0xc290814180412,0xc31c014180412,0xc319c14180412,0xf440814180412,0xe8c0814180412,0x6c28f00814180412,0xc28700814180412,0xc30700814180412,0xe14700814180412,0xdec0814180412,0xd3c0814180412,0xe340814180412,0xdac0814180412,0x1c830840814180412,0x6c30840814180412]
set_option maxHeartbeats 0 in
lemma Zmi : Zg Zj Zfq := capStep ZB (Zq 269 312 0 (Zb Zl 257 (unW 0x5a9f90fd0f74adf59f50f92f5c5a7f90f9d0f4f1df59f50f92f5cdb54f8e0df1c16b6cc6a1fa1f44f6cc60cc907c82fcd77cccb8f0d8e0df5bb32f2016b6a1fa1f26cc602202cc67ccc225bb32fdb911df8e0df1c16b1c6cf744f694f606d30f07cebcd77cdbb8f0d8e0df5bb101e4f6b72685f60fe5df0e1016cf6b7cb02df115bb211df3b6cf3b9bf1df5c3b563f59cd63f0d5c63fcc63f5c7f63f92f20107261b60203b61b225bb10138f14221ef01072685f601103b6b63f72f163f15bb10e290fa1fa1f209f2690d0f707c7c990e2532f0e190f90fe4f2fc8df90d79df11d0f707c7c990e15d711ef8e0df1c44fdccddc7c0e22f6b63f22f0d7e0df39f 32))) (by decide +kernel)
def Zfr : List Zm := Zr Zh 256 9 [0xc31480814180412,0xd480814180412,0xf480814180412,0xdc8300814180412,0xe140814180412,0x6c0d380814180412,0xd934c14180412,0x6c0c302814180412,0xc0820383c180412,0xc0978203c180412,0xc4c08203c180412,0xc2808203c180412,0xc28203c180412,0xc30203c180412,0xc0820b4180412]
set_option maxHeartbeats 0 in
lemma Zmj : Zg Zj Zfr := capStep ZB (Zq 269 312 0 (Zb Zl 245 (unW 0xd30001ff91fdba20001ff340001ffcb67fa1f51c3bbb6a02dfcb00bbcb8c6df7fd591f5691f692f431df90c1df1b67f9a1f09f5690fd0f709909fd9fd32f95331dfccfb1df67fa1f09f5699cb3f6b76b16ffd32fccdb6577131dfcc1df1b32fc2f5badf7b60001ff031dfbc1dffd09f32ffd7640001ff961df09fcc7e50001ff90f6bd0fc7f6b790001ff92f138f152412df85f2011063f63f6b63f72f163f1e15153b3b59f92f6c311df921f1c1130f51c9744f6964d6d9b8f30f5bb21fbb53b576f90f9d0f59f5f1df50f92f5c411df976f1c11990f01c9744f6964d945fd0f7930f6b7c9976f5bb9bb76fd711ef76f6b1123f0e90f0744f63f0df60dc90d0fdcdc7c3b6b25fb60001ff50f50fc90001ff76f592f92fbb76f702df590f9d0f50f76f92f 37))) (by decide +kernel)
def Zfs : List Zm := Zr Zh 256 9 [0xc28082038180412,0xc082038180412,0xc7c0838180412,0xc4c0868180412,0xc300868180412,0xc280820a4180412,0xc300820a4180412,0xc30096c180412,0xc28088020180412,0x98088020180412,0xc090820180412,0xc09c020180412,0x740820180412,0xc28f00820180412,0xc700820180412]
set_option maxHeartbeats 0 in
lemma Zmk : Zg Zj Zfs := capStep ZB (Zq 269 312 0 (Zb Zl 280 (unW 0xdb1b5c6b3b6b73b63b601b903b70d3b5bb5cdb5ccb3f63f5e31df1bfc1dfcb53b6af3b3b51b3b3b533b3b5d60df8bf3cb5cb573f555ccb5cb592fcbd31df76c38f1ce4fe4f0e4f0e76767293b07c02df76c6c577db76c1c6b0e7676779063f3b76c6c577a521efa521efb921efa1fa1f738f772179df38fe4f38f179df73f73f52addf38f77dd38fcc7b3f5f4f1c3b3b990f69c9d0f7996b7c0996c96cf4fdb3bd4adfa1fa1f53b90fd0f88f6ca1fd50001ff3bd4adfa1fa1f53b88fb3fa1fdb9551beb590f69c9d0f7256b509505f0e59c00001ff91fec1df551beb5eb691f52556bbb50d6df7591f92fa1fa1f509f9b5509f609f00b3f5509f709f032f509fd56dfb40001ffccdd920001ff1c1dfa1f51c3b6b600c0b3f7032fcc5bbb40001ffed0001ff5cc3a0df 38))) (by decide +kernel)
def Zft : List Zm := Zr Zh 256 9 [0xfc0c280820180412,0x840820180412,0x30840820180412,0xc30840820180412,0xdc40820180412,0xdf80820180412,0x6c0c300820180412,0xc40c0820180411,0xc304c20180412,0xc302820180412,0xd447008180412,0xcec2808180412,0xe382808180412,0xec308408180412,0xcec3008180412]
set_option maxHeartbeats 0 in
lemma Zml : Zg Zj Zft := capStep ZB (Zq 269 312 0 (Zb Zl 305 (unW 0xe23b3b26990f96bddf72927c29225c2e29990f6bddf22927c2925c4e23b6cc0e2896dfcc896df22f77c4e23b6cc0e2896dfcc896df22f77c1e2f01df1b5c0e3b1bcc79af1df3b70d3b0e5cdb7c5590f006b9c0d0f50b3f6b56bf90df27c557c290001ffa31df640001ff55c5c590f500bb25f05055d9f58c6df5bbb9f259df0e1c1b0e3b663b3b0b60b1c3b1c1c3bdddc1c3b1c1c3bd02df3cfbc0df3cfcb0e1c3b6c6c6af63e6c941df5e02df3b90fd0f59f6b50f92f6cdb1b553b3b590f179df3b561b90f1be4f0090f056b590f573f73fbb590f5cdb95c00e3b90f90fe4f073b63b63b9d79df3b3b79b3fb3f6b93b5bb5c5cd711ef541df590f90f9d0f7f1df5c441df9590f50e9d0f5256f1df57c5955c0e59db1b5c90f51e3b51b1b3b3b523b3b57c9253b5c0e55c5c5255c241df5b02df7e5dfb3f7c 40))) (by decide +kernel)
def Zfu : List Zm := Zr Zh 256 9 [0xc086a5ce80412,0xc4c0868e80412,0xc300868e80412,0xc08383c14440412,0xc283c14440412,0xd8c3c14440412,0xc08b414440412,0xc090814440412,0xc0b5014440412,0x740814440412,0xc700814440412,0x3540814440412,0xf580814440412,0xc40c0814440411,0xc700814c00412]
set_option maxHeartbeats 0 in
lemma Zmm : Zg Zj Zfu := capStep ZB (Zq 269 312 0 (Zb Zl 331 (unW 0x3d1b88744f08f08f60902a7df3beb71bb8f9ffdf1b4bc0ee3f1bb0f6b0f66b0f0b60be3fb0fe3fe3fb0fdcf7f61c0be3fb0fe3fe3fb0f3c0001ff3cf60bdc3cf1e3fd1fd1fb0f24fd1f6d1f24fd1f24fd1f100e1befdfbefdfc101ef07c101ef60cd79df117190c90e1c201efd711ef1befdf11222e16d1e1b0fb0f11226d1e1c201ef5e1d1f6b16b744f60903bb0f7b8f0db0f171fe30001ff0e1336e1b0fb0f11333e173f3e192f1138f1c101efc101ef0c101ef7c101effc8df67606d6d0e1077512df70e1724fe3f6b744f76760790763fb0f724f24f17db720001ff5e0001ff3f60dfe3fb0f16260c201ef0c0cb06b58f38c6df7fd1691f692f21b1b2befdf6986fbc6df702286f9fd2fdc201ef21b6cc286f20e22f6b22f2fdf80001ff209fcc7db9221beb290f69c9d0f7226b209205f0e29c00001ff91f5f0001ff221beb2eb691f1e26b320d6df7291f92f320001ff99b1df0e2eb2fc6df7fc6df69c2026bf1f90d5df22 46))) (by decide +kernel)
def Zfv : List Zm := Zr Zh 256 9 [0xc7008175c0412,0xc700821501c0412,0xd447009501c0412,0xd4409501c0412,0xc290814781c0412,0x6cf00814781c0412,0xc700814781c0412,0xdac0814781c0412,0xc0820a4781c0412,0xc088020781c0412,0xcf00820781c0412,0xcec08781c0412,0xe3808781c0412,0xc0b60141c0411,0xc29b690141c0412]
set_option maxHeartbeats 0 in
lemma Zmn : Zg Zj Zfv := capStep ZB (Zq 269 312 0 (Zb Zl 160 (unW 0x2292f3c3c7bfb3c44f7b21ba821efce044f3c7b23cf3e07b7b37b4b37b1e037b3921efa1fa1f287b08f153df286f2ccabddf08fb43df232fbeddfd921efa1fa1f2008f7b08f6153df286f08f2ccabddf1d08fb43df232fab11ef08fdba1fcc82f9a0dfb3f4db38fa1fccfc6df5afcaddf82fb3f46b0001ffd4adfa1f82fb3fa1f94f980dfa1fcc980dfb8f980dfa1fcc1d0980dfb8fa1fe0f44fc7f74adf74adf92fa1f09f22f22fdb1bc921ef7b1b08f153df1bb01dfb3fcaddfb3fb3f08fcaddf979df7b31fb8f7bdfedfd1fb0f11744f60903bb0f7b8f9ffdfb0f1d1f 28))) (by decide +kernel)
def Zfw : List Zm := Zr Zh 256 9 [0x6c083910141c0412,0x184083910141c0412,0x1840910141c0412,0x740838141c0412,0xac0838141c0412,0x1800c0838141c0411,0xc40c280820141c0411,0x2180820141c0411,0xde19c141c0412,0xda408141c0411,0xc40d0408141c0411,0xf6408141c0412,0x7408681c0412,0x3680c08681c0411,0xc081448f40412]
set_option maxHeartbeats 0 in
lemma Zmo : Zg Zj Zfw := capStep ZB (Zq 269 312 0 (Zb Zl 403 (unW 0x9660001ff115c90145f1fd7fd721bb6bbb34f22f119f1f158f58f6b20d5df7dbb2e1b0b660b60b1e1b65f4c60b0b1b1b9b1b1b65f4c60b3b0df3cf41e1b4c4c60b0b5bf4c3b0df4c1b340001ff4881beb881b2881b1b2f6ff6f1e8f6f20e4873f841b1e492f4208a6a1fa1f208f08f6008f4d086f153df21da5af5afb43df24b2c32ffb3c3c7fb3c7b70621ef1b0621ef1b1b766a0f69b7b0dff7fcbf0b4d0df29bf7fc0f8af45b0df7bfb3c7b3c7b0e77b77b773c7b1b70d77b7f1b2d0df1b3c7b1b7bdd771b0d1b0df7b7b4b1b4bac7bac7b77bac7bac7ba921effbfc8dfa1fa1f2fc6dffc6df608f086f2153df26afc6dfb43df22fc8df32ffb12f12ffbfb12f12f4465f9bfb12f3443fb12f34313f1b94f9b133b6f9b9c0df3fb12f12f43db3f4aff921ef33d32b12f1e2b4b2b2d2d0e2b2d2b2b2d1e2b3ccc6a0f65f3821ef29fd02df3b0dfbde0ffbfba0fe0fbd230dffbf7fdcf7fdc82fa0f82f4cdc4d4ffbdd11f4e0f7b8684ce0f88a1fa1f886f21a1f2a1f82f4c84ca1f2a1f247b32fddc10001ff5e0001ff4e0f7b0e82b831382f833473f4b7b4c7b92f2721ef2721efe921efa0fa1f979df44fa0fdc0e59fe4fc7f59fa0fe0ffb2721efdb82f1e0001ffe0fdf8df 57))) (by decide +kernel)
def Zfx : List Zm := Zr Zh 256 9 [0xc301434940412,0xc300814580412,0xc0814491c0412,0xc08176c480412,0xc0814c8480412,0xc08f814480412,0xc4c0814480412,0xc300814480412,0xc7c0814480412,0xa80c0814480412,0xfc0c0814480412,0x3700c0814480412,0xbc0c0814480412,0x980c0814480412,0xc30081434dc0412]
set_option maxHeartbeats 0 in
lemma Zmp : Zg Zj Zfx := capStep ZB (Zq 269 312 0 (Zb Zl 426 (unW 0x660001ff6dd79df45feb6d90f950f72f85f50fca1df1179df45f77a1fa1f290f16d6deb90feb234f34f16b34f0e10c0df173f73f1fdeb9caf7cd77d4adf45f0e76b76b97076b34f22f77c777dcaf6af911f99caf1cd977244ffe5df45f1e96b34f22f0d7c917d97dcaf99caf1cd974211ef72296b3b6bfe5df3b99096b34f22f17c917d8d0df9e01df1a00001ff1177a1fa1f21ebeb316b34f22f11380df5b6df7d1127d1917db45f790f709f1e7034f76b171777d711d56df99117f0001ff45f190f722d0f799034f16b0e19017d0e19350001ff730001ff11f12df45f1eb7211eb1eb334f16b886df11960df14d8df717d92f350001ff791745f7fd7fd6af32f76b76b7034f22f71758f58f6b7d82df717dca0001ff27d4adf45f7a1f90f190f744feb09c234f34f44f22f2288f50f50f88f6ba1f12eb550001ff191145f1fd7fd72eb9334f22f119158f58f6bf1f0d5df7d1db6a1dfeb45f9fe5df45f96debeb90f190f76b745f234f34f98f22feb98f98f6d50f50f98f6bebeb17dc621efc621ef6d6d1d0fcd0d0f011d0f7d0f0c0df0dceb2e1d0f7d0fa22df00c0df01d0f0e1f40001ff9550001ff6d6d9d0febd0f9d0fd0f9290f9050f99200d09d0fde1df9eb11 57))) (by decide +kernel)
def Zfy : List Zm := Zr Zh 256 9 [0xc300816940412,0x30840814340412,0xc30840814340412,0xdc40814340412,0x6c0c300814340412,0xc304c14340412,0xc302814340412,0xc281434941812,0xc0814594c1812,0xc0820581812,0xc700814341812,0x6c0c280814341812,0xc3008145812,0xc2808144812,0xc3028143412]
set_option maxHeartbeats 0 in
lemma Zmq : Zg Zj Zfy := capStep ZB (Zq 269 312 0 (Zb Zl 392 (unW 0x720001ff1e150f0e172f011220e1017c85f122f18b11d0f101f90df2896df28e131f134f1e122f772711722f70deb1e122f78b7896df8b1e1886df122f7711140001ff1c621efc621ef16d6d11d0f1cd72e0d0f0e0dceb1e1d0f711f002e1d0f117001150f30f59f0d1c7fdc6e0df172f84f92f0d21f50f144f0d0c7f3b30f03b0cd70d0db8f6d72f522df00d30f121ff1fdbb10001ff370001ffc10001ff277db77dc54f2700d0fab0001ff2e03bc377bb0001ffbc3bc00f00001ffeb59febdc896df23f17822df7eb06dd0feb85f85f01eb1bc491df0d10d22f22f116f716f22f0d6d18b0d1886df22f0d22ff1f7c1190f006b06b16bd0f107c2b22df7c1f49df16bf90df27c2117c11c30001ff930001ff16d6d190f1001db1b6fd9f350f1e1d9f3111af1259dfb7f6d90f6bd0f59f72f2b0001ff50f92f921f6d6d30f90f90f4211ef0230f0cd79df3b30f6b3b6bd0f799250f72f96b19230ff1f21fd711ef21fd711ef1fe5df90f90f945fd0f50f950001ff50f16d9190f6d2926d8a0001ff19d0f19926d8f1df17c50f0e19216d16d191f4ffe5df3b990f9c96b96bd0f799050f6b896df896df7c90f1f9f4f 54))) (by decide +kernel)
def Zfz : List Zm := Zr Zh 256 9 [0x820141c045535,0xc08141dcc0455,0xc0814180455,0xc0820180455,0xc0814440455,0xc0814601c0455,0xc0814c81c0455,0xc083c141c0455,0xc08a4141c0455,0xc280820141c0455,0xc0880141c0455,0xc08681c061d,0xc08143418048d,0xc081418048d,0xd0c0814341806]
set_option maxHeartbeats 0 in
lemma Zmr : Zg Zj Zfz := capStep ZB (Zq 269 312 0 (Zb Zl 619 (unW 0x1d91df0d16c3b55c121f57cb70d36df1f150f110d372f0e1db39f31339f6d0e139ff9f1f9f14f14f314f1180f80f0e180f30e180f10d931339f9dbdb1154f0d0e14f93396d133f1150f0af7c117c14f93372f10721ef11db0af0e1db35d5df1f1e15d41b60b60b9b1b43d60b0b9b1b4e9f60b0bfe9f4db1b4469f0b43d4e9f38fac7721ef4727b479b11ef9b11ef6737bac17b4713fac17b71b1ac7b47dbacac7b720d14ac7b5b444bac4b4ac7b47b4147b4acccdb646db4cc431f4cc63521ef3521ef344386f212125f2282f0bf47c3521ef242b44acac7b4acac7b667b60b6637bac7bdc0dfdc0df13fac17b60b0b9bac7bddec0df9bacac7b60bdc0dfdc0dfacac7b05f05f4bacab7b67b0e05f7b41b72d9bac762e46df4721ef6670b0b66379b24713f0d176e42df0be42df29b1b11f47dd33f5b76e42df20d201f7bf1b01f05f44b01fab701f201f201f10f227bbe5df2a21ef1a21ef6634337b37b3361e317b44fac7b22639b337b1e37b3367b4b3ab7b0e37b4763e46df4721ef0a21ef62d33731476e42df3e42df133179b1b476e42df326f3373143344634b4ab7414311b63639b0e1680f19b1b1e9f6314f1125f1b11630e171f9b1be6adf60b6e42df0b9b1bdd11f9b1b33fe9f14fe9fcbc5f1bcb05fededcbedcbed11be6adf636e42df39b0e19b1b1e9f0b6314f1180f80f116ed30e1ed226362e36db2e3ac34322e31386adf9b1b22665e360e34b3ab1e344db1b4434313f1bdb1b133f22df1bac0df343d3521ef33d37e2b4ac1b1bacac1b31b31bac 71))) (by decide +kernel)
def ZfA : List Zm := Zr Zh 256 9 [0xd0c08201806,0xd0c08144406,0xc09fc38141c06]
set_option maxHeartbeats 0 in
lemma Zms : Zg Zj ZfA := capStep ZB (Zq 269 312 0 (Zb Zl 77 (unW 0x4dbc90001ffe0f7b401f4b7b42b431382f482f332e17177371772e17711b0fb0f0e177311cbbc0001ff1b5cbcb575773b75ccb773b3b5cb573b3b5cb570d3 8))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZvX : List Zm := (((((ZhI ++ ZhJ) ++ (ZhK ++ ZhL)) ++ ((ZhM ++ ZhN) ++ (ZhO ++ ZhP))) ++ (((ZhQ ++ ZhR) ++ (Zfd ++ Zfe)) ++ ((Zff ++ Zfg) ++ (Zfh ++ (Zfi ++ Zfj))))) ++ ((((Zfk ++ Zfl) ++ (Zfm ++ Zfn)) ++ ((Zfo ++ Zfp) ++ (Zfq ++ Zfr))) ++ (((Zfs ++ Zft) ++ (Zfu ++ Zfv)) ++ ((Zfw ++ Zfx) ++ (Zfy ++ (Zfz ++ ZfA))))))
set_option maxRecDepth 16384 in
lemma ZN : Zg Zj ZvX := (Zc (Zc (Zc (Zc (Zc ZnF ZnG) (Zc ZnH ZnI)) (Zc (Zc ZnJ ZnK) (Zc ZnL ZnM))) (Zc (Zc (Zc ZnN ZnO) (Zc ZlV ZlW)) (Zc (Zc ZlX ZlY) (Zc ZlZ (Zc Zma Zmb))))) (Zc (Zc (Zc (Zc Zmc Zmd) (Zc Zme Zmf)) (Zc (Zc Zmg Zmh) (Zc Zmi Zmj))) (Zc (Zc (Zc Zmk Zml) (Zc Zmm Zmn)) (Zc (Zc Zmo Zmp) (Zc Zmq (Zc Zmr Zms))))))
def ZfB : List Zm := Zr Zh 256 10 [0xc08141c04a010e1,0xc08141c045c10e1,0xc0814180410e1,0xc0814601c0410e1,0xc0820141c0410e1,0xc08141c048825,0xc08141c04541025,0xc08141dcc041025,0xc0820141c64041025,0xc08141c64041025,0xc081418041025,0xc082018041025,0xc0818041025,0xc081444041025,0xc0814601c041025]
set_option maxHeartbeats 0 in
lemma Zmt : Zg Zj ZfB := capStep ZN (Zq 269 498 0 (Zb Zl 850 (unW 0x2700987df0b3431ef012f5e0d50001ff0e00c0e09b8c270e0151df0a0e03bc37002b0ab0e038c70f0b6768c00b00b0e02f2df30b369b1b600b609b0db00f2f0bf2f09b8bdb8b68b0f2f09b71fdb71f60c90001ff0621df8be30001ff0b60b68b60c0c01f2dfd22df0b0b629fb7f690001ffe60001ffa7fa60001ff42f8bc5f8bf2f8b42fed55fed26fed8cf8b42f0ba90001ff0b9c440001ffeb0001ff960001ffed9b1b0b6db0b0b654f0b9b1bf80001ffccf9b8bdb8bf2f8b9beddbfed0b6e60001ff0beded26fed421df8ba20001ff0b60b69c9c0b0b0f2dfc22df0b0b69b1b0b6db00b654f09b0db09b8bdb8b0b68b0f2f09bed33fed0b6ed026f0321df8b8d0b60b68b69c9c0fe2df80f0b0b64ac63632e0cdddb0c0c2b2b3c0e2bdb2bababb6f02b2b1e0c6ea2b0eabc2f0eab0c0cc86df8331efaa20f2d646a0e0c2b2bababa4b4b2babab6ac6db60cdd60c42f60c2b3c2b74eabdb02b0c0c0ea0c2bc2f1eabc86df8331efa2da0c2bab62bab2b21b6e0db2e03c0e0e11df0aa0c0e01131ef2ea01ea3bc321e02b0ab00eadc0b62269031efad531efd531ef9c00ee2df30b364ac63632d3436db0b14f32dac40bfab34b0df32b2bdd3c1e2b05f2ba2babab0c2b00e2baab2b0eab2b0eab2b0eab2b0eab2b0eab2d2dac6440b60b613f13f0b0b16331eab2dac6ac0b60b2dacb5fb5f611f0bb5f0b2d60f29f60fab60f60fb5f60f7eab2d2d60b660f60f0b0b60b0b4bab0babfb7bfbfb7b7b444c9bfb7b443fb7b4313f1bdb9b13323f9b3af3fb7b4080df03f2bf1bf33af3abf67dfab8031efab2babab4bab2cab2c4eab2b0eab7031efab1e2b4b2b4b5e2bab423336f5331ef4531ef4fb37b331413313311a0f70f423342f1e314f67df35f8031ef330e4334b34b42c343134335f7031ef344347b34b414343415c1c3131c0e11c5c123fdb9b3db11f67dfad8031efad80f0e1adad1ad180f1adad7031efad1100f30e15c180f145bc0f242c0f1481f1225f193fc0fc0f5b4080df2080df1fbc0f7bc0f94f9b4c4c3213f13f4c4c114f67dfc0f8031ef62f5b0e4c0f62f4c0f62f5b462f4b5b4b42c62f62f7031ef62f4424145b47b5b4b45b4fb7bfb7b33fb7b33c8f0e393ffb7b2203f2bf1bf389f33fbfb7b7b42e3137bf67df96f8031ef52f3352f3352f3352f3352f4b34b32c52f52f7031ef52f7bfb00f7bfb7bfb7bfb7b7b4bfb37b 109))) (by decide +kernel)
def ZfC : List Zm := Zr Zh 256 10 [0xc0814c81c041025,0xc083c141c041025,0xc08a4141c041025,0xc4c0820141c041025,0xc280820141c041025,0xc0880141c041025,0xd0408141c041025,0xc4c08141c041025,0xc2808141c041025,0xc40c08141c041025,0xa80c08141c041025,0x6c0c08141c041025,0x980c08141c041025,0xc08141c045425,0xc08141c0410e5]
set_option maxHeartbeats 0 in
lemma Zmu : Zg Zj ZfC := capStep ZN (Zq 269 498 0 (Zb Zl 997 (unW 0x9b1bf331ef60b6f331ef0b1e9c623f0b9c9c1eaf331ef1ea9b1b94fec669f0b9c9caa20f0b60b6a9c9c6aa4b4b0b0b69b1b60b60b9b1b4b0df14f611f0b14f0b9b1bdd0bf60b4b0df0bf2ba51df1b2b05f2bab2b14f2bab9b0df0b0b65b0b0b60b614f13f0e0b6ee2df0b46f3c4131ef3c6802fb3c820c851f51f02fb3c822d60001ff9b8c0df212f8a12ffb3c8e80df12f23d22b8c2fc2fab0efb8fb4fb4fb4fb12f8612ffbfb3c81b1b9b9b225b49b4fb12ffb590001ff12ffb3c6fb012ffb74f3c1b9b0cfb09cfb3c0e9cdb9b9c9cba6dfab331efaae1f0eae1faa2bfbd2fd2fabfbfb2dfb2dfb2dfb9cfbaa0fb63c20ffb12ffb3c9b1ba0e9c1131efa9b0df2d9b2dfb2b2bac2bfb7b2b2b02bfb7b430c2b02bfb7b433db9b3af32b2ba2bfb7b4080dfab33af3f67dfaba331efab2b5eab2babab4b4b2b2b62bfbfb7b41b1b3af3af334b4b2babab12ffb1b12ffb1b3ca603c663c60b0cfb012ffb3c7b0dfdc6560001ff0bbc0df0b0fba3c12ffb3c851df3b0df60b7b0dfdc2bfbab0efb2dfb6fb2dfb2dfb0b3c66ac2df0b0b60b6bc0df7b0df0e0b6dc0b9b0df2d0b2dfb612f83c31f88afcc268db55f02829c20c802d5f8228af950001ff9c27ea4faf2b8ab4844242aabd11fcc086ccc5f8cca9c9c2a5b494f4faf2b2bdbf3c2b2b8acac2d32b2b02b832d30c2b02b8338afcbf27f32dac2b2ba2b806fab327f32babab0131ef3eabd2fab2d2dac2b2b62b891f06f27f27f334b4b2babab12f83c781b762a8076879b20c807876060001ff0b3d0df29b1b08a7951df87626b0df241b2b8ab484624243dac2df0b6a131efa131ef0e63d0df6b0df0b0b6225b40b4646f3c4131ef3c73c7b776131ef6131ef6707b3c3c7b0d70c3c07b7560001ff1b1d0df1b3c7b54f7b6f3ca7b71b0df5f7b3c7bacac7bd51df3c2b7bab7b77bac7bac7b9d3c1b3c7b1b77250001ff3c1b767b71b1b71b7f2dfac1bac7b12f3cccdb686dbddcc8db84fcc6dbdd080c0d5f9ce80001ffcc2dbfcc9cf3f1ea9c2bab4b11dfccfaf050001ff06cca9c26f2df4cc2b1b3c2bac2dac0e2b31f2b91f829f2b080c027fe80001ff91f3db91f27f2ba06f2b0131ef1eabd2f2d2b606f27f32bab2b3c3c7b9b3c3c7b667b60ba607b3c7b7af7af0c3c07b6260001ff0b7af0b9b3c7b251df48f9b3ca7b60b7af48f7b7bac7b2b7bab7b67bac7bac7b3c3c660b620f3c12f3c60b0b60b5f2dfac0bac69b1b712f9b3c760e0b667a0ba6079b1b16f70c16f076560001ff0ba8f0b9b8cdb54f794f23fa768c8c16f8c9b10fdb72b4a0001ffab7610f16f10f721df10f65f0b67660b78c60b0b60b0b4f2dfe22df0b0b63c3c7b5a6df3c4431ef0e09b5e0f21df0e00c0e074f3c7b248f009b0a0e07b7b37b002b0ab0e037b3c3c74f6260b40001ff00b00b0e03f2df30b36 128))) (by decide +kernel)
def ZfD : List Zm := Zr Zh 256 10 [0xc08681c0410e5,0xc083814601c041051,0xc0814601c041051,0xc0838141c041051,0xc08141c041051,0xc08141c04a0112d,0xc08141c045c112d,0xc08141804112d,0xc0814601c04112d,0xc0814601c04127d,0xc08143418041041,0xc081418041041,0xc081418041159,0xc0814180410d9,0xc0814601c0410d9]
set_option maxHeartbeats 0 in
lemma Zmv : Zg Zj ZfD := capStep ZN (Zq 269 498 0 (Zb Zl 786 (unW 0x4233f531ef420f1e31413314d31170f8c423333f3a331430e434b42c34143370f3481f4434334b414334141f8d3138d0e18d8b18bdb7bf8b26f42f11ad0e1ad114dadad8d80f0e130e1adad1141f8d0108d41f0108d41f1c5fdbdb0c4ff80001ff01ad0e1e131ef01a86dfe131efad01ad8d80f0e1ad0ad180f10055fbbf84f054f084f51f025f084f8b25f8bf2ff2f0f2f084f5d31f5d28f0db0c60001ff8b8da90001ffc60001ff590001ff791df8b0c0c8b0af2df80f1a0001ffbbf5dccf0d90909cf9db2af090001ff9760001ff0d0ef2f900951f0290001ff90e1fc60001ff8b790001ff23f8bf2f900a6f08b031f5db6f5d90f80001ff9dbf50001ff5d5dc4f90d90001ffd91df8bd52df5a1df90d98b0c0c8b8b009f2df5f0001ff1a0001ff94f5d42004531ef070fbe070f56f4200db2e0434409431ef04b1e0a99df04370f30e40030e0340470b4f0847df8431eff531ef02d5e0b4f0b4f2e070f56f470b4f0dd2e043440743dfe131ef004b02c00a99df04370f3646303030068f3600141f86bdf606b4f08d0108d41f111f0b60db01ad116743dfe131efad01a99df01ad8d80f616ad680f168f80f600477247c0f1481f7742f193fc0f050df04ff131ef5b472050df12dc0fac70b6050df707ebfebf050df050df07462f0e4743dfe131ef62f62f4a99df62f462f4b42c62fc0f5b481f4462f62f5b1468f5b45b74b45b42286bdf0e0b4f5e093f96fc3fe2f22ecf7431ef1bf089f002d0e044e0352f352f0743dfe131ef0e0a99df0368f52f4b02c096f363652f030068f36e531efe531ef30e0ddec33f0990001ff064f064f00460001ff042f8c31fec8cb6f064f042f40fa7f40f84f064f0460001ff40f20f0a0001ff23f8cec8c064f004b960001ff40fbbfec55f28fdbe60001ff55fb6fecec33f0cbf055f29f0064f064f064f64f0e0acf042ff3f8c31fec8cb6f064f64f042f40fbbf40f55f84f40f40f84f064f0a61df40f5c2df9cf661df8cec8c064f0e0032dfe50001ff40f21d003431ef0dbfbe0dc8c21d1d0064f2e0340f3200ccf2e0340f70fdc4c21d008c1e03340fdc4c21d3431ef00f80001ff3e0f3f1d00340f55f0dc8c039b1bf331ef60b6f331ef0b1e9c623f0b9c9c1eaf331ef1ea9b1b42fec6f51df0b69f0b9c9caa550001ff0b60b69c9c6aa8f2dff22df0b0b6 107))) (by decide +kernel)
def ZfE : List Zm := Zr Zh 256 10 [0xc0820141c0410d9,0xc0820141c0411d9,0xc08141805dc102d,0xc08141804a0102d,0xc081418045c102d,0xc081418b804102d,0xc0814341804102d,0xc0814601804102d,0xc0820141804102d,0xc2808141804102d,0xc3008141804102d,0xc7c08141804102d,0xc08201804102d,0xc0820144404102d,0xc08144404102d]
set_option maxHeartbeats 0 in
lemma Zmw : Zg Zj ZfE := capStep ZN (Zq 269 498 0 (Zb Zl 907 (unW 0x1d1f24f01024f01004d024f8b18b71f0f2f0171f71f8af0e100100090001ff18b71f71f0e1301071f12d1f24f6d1fd1f16760001ff0b600b6024f0200ededf2f024f8b28b03f2bf1bf0f2f0371f71f8af32161e71f6003000a0001ff38b71f71f32371f6f8f0b13603071f8b6c5c6c5c0bc5f6c5c97ff8f6c8b460001ff8bf2f8bcbedbb8afcbbbcbedbbcbedbb0a0001ffcbbbedbbcbbbcbbb2afcbbbcbbbcb1641f5c11510b604531ef010509b1b168b1510b601051b116ad1bb51556005001519b15bb680f110e56010151541f5c1183f5120154d05001007f6231ef0076ff4f158b1151cbf20f60001ff105b70df115ad1bb5dbf110e500500151b70df15bb580f115515101015155c15122150151e15011518e0df8b8b133f28b0e15b90df180f115bb510e52150e151b90df15bb580f110e515151525c6c65c5c16db0b6c65c00b6160001ff06c0206c8b28b03f2bf8b0f2f0cbedbb26fcbbb16adedbbbbcb6ed0bb0cb00790001ffcbbbedbbcbbbcbbb680f0b1cbbb6cb0bb0bbcb12004531ef06c5e04d0e0d50df79f1223f0033f2e01bc3311b4f0e080f013e0313bc30e10b4f0bb2e031121ffc0106cfc5c21f11dbc60001ffededf2ff2f4d0fc51f0ccf10e1ffc8b118bf2ff2f00a6f07231ef015d5dd60001ff0e10011ad5dbb5dc4f100dbf1a0001ff118b5d5d0e130bb5d80fb6f0e1c4f05d1e12e051f007f6231ef0075f6c75f0e0dceb11a60001ff1e0a7f07bf0e01bc1e13e080f010e00e1bc1e11e0bb0e00e1eb17f21217f0e193f8b6b8b18b8b6b8b6b6c8b8b6beaf0b8b8b06b090001ffc60001ff8b8b06b17d0dfbb090001ff1bb17d0dfbb17d0dfbb8b1bb80f8b11bbbb7d0dfbb1bb1bb1bb1bb6bbbbb16b225e093f8b6b8b6b03f2bf8b1e06c0e010e04d0e03bc1e33e08b8b6b80f010e0bc1e31e08b6bbb0e0115e08b6b16b8b00a6f07231ef06c0e029f11e01bc1e13e0116b80f010e0bc1e11e016bbb0e04ac2d6acac46db0b634632d3430b6db0b1366d1df0b14f32dac40bf03f2bfd031ef34b0df30eab2babab4b8eab2babab7c2df12f2e2babab2b2b0eab4ac20f6acac46dbdb634631e0c4d0cdbdb0e0cdbbc1df0c0c3ea1bfa0caa1eab4baba431efa431ef2c0eab0c0c0ea12f1e2b2cab4b1e2b0c0cabaa 104))) (by decide +kernel)
def ZfF : List Zm := Zr Zh 256 10 [0xc0814c004102d,0xc083814601c04102d,0xc082014601c04102d,0xc0814781c04102d,0xc08203c141c04102d,0xc083c141c04102d,0xc0838141c04102d,0xc0868141c04102d,0xc280820141c04102d,0xc08681c04102d,0xc7c08201c04102d,0xc4c08141c04a02d,0xc4c08141c045c2d,0xc08141d28042d,0xc08141864042d]
set_option maxHeartbeats 0 in
lemma Zmx : Zg Zj ZfF := capStep ZN (Zq 269 498 0 (Zb Zl 827 (unW 0x141f8d3138d1e1f0f80f80f0e1031018d8b18bdb660001ff8bdbfdb1adad0e1ad1e1adad12c3f5e0c8f3e05b2e096f60f260fdb0089f002c00b30dfae4b8dba4f5b5b8ec1dc0f284c25b82c0f18e60df1807bdf12360001ff193fc0f06f5b85b5b806f206f12dc0fac1dddc90001ff06f06f3213f13f06f06f11250df62f4462f8462f462f462f42c62f4b4394fc3f332c3f20e303e300e3c8f0e393f96fc3f0e32203f2bf1bf389f332d0e34b4b1e382e313b30df52f3352f52f352f352f352f32c52f4b38448443f60b8a4a680b4d9f28dd43d48499f60b29b1b8ecf41bf484d9f241b484488460b443d1e49b448448464e4ec0b4c4ec9c9c49c9c950001ff9c5ea469f4c9b0001ff0e469f4c49c9c0ea69f4c0e40b960001ff49c4aafb7bbd4c48640f4db8db484f61bf1bf080c0d5f212123f22f3f0ea03f2bf1bf2faf2b82bab84faffaf422afafab2b42b2e41bfb67b0b4610f0b0b64c246ec29c2424d631f0b029c6750001ff0b9c2bea41b1b0a0001ff444b62c0b2c0b4669f0b4c249c20ea9b4c0e42c64b0b4b40b64424aa4ecfbd4f7b4ca410fecd4f040a97f00d4f0404d64f0e0bbf0d4ff3f8c4ec8c260001ff2bf064f64f0440f40fdb444be80001ff4b42c40f4004007a0001ff40e40f0e42c40f4bf8f4b4303040f44ec1dfbeb7b1d0b20b42aeca0b02570df2481f24dec022bbf2570df8c2af41d40feca1d10f216f201f10f10fec01f81f44bec4b01f2c10f01f10f201f10f2290001ff01f0e10f01f81f401f2c10f4b01f201f201f10f01f1b0beb0b46fb7b0b46a0ba081f0b84f0b20c0b7f0ba8f23f660001ffa03f2bf1bf10fdb81f01f0e10f2b97f2bab10f10f1a0001ff10f81f10fb6f0b01fab2b421e0fb0e0a4e0c8f0e04d0e0dc8c421bf0040f0a089f004bc3344b4f0e04b04b02c1e0343bc30e40b4f02c04b0e03470f37f42987df44531effb2e0ccf000c0ecf2bf1bf8cfabc3435f0b302b02bab03bc0e34ab2b70f37f424531ef004c3e0f3f20e2bf0040f0e3430dbf0400340f0e343045b0b040dc04099f04d0dc3d45b9e1df0b03d04301df5b5b0e4004005b45b301df5b0e430105b4 98))) (by decide +kernel)
def ZfG : List Zm := Zr Zh 256 10 [0xc0814601c64042d,0xc0820141c64042d,0xc4c081418042d,0xc099414601c042d,0xc4c0814601c042d,0xc0816981c042d,0xc4c0820141c042d,0x7408141c042d,0xc7c08141c0631,0xc0820141c04cd,0xc0814341804d2,0xc08681c0676,0xc082018048a,0xc081444048a,0xc083c141c048a]
set_option maxHeartbeats 0 in
lemma Zmy : Zg Zj ZfG := capStep ZN (Zq 269 498 0 (Zb Zl 687 (unW 0xe60001ff10feb1b7fbeb7b760b36f0b66760f0b60f635f7570dfeb4c81f7b5f4cbc760b0b570dfeba7f4c740f4c60f7668f0b990df790df1e10f710f10f2c762e10facf71f24fd1f6d1f717df60b24fd1fdbbc6ad0b24fd1f322df87f668f0bb5fbc1e71f62e71fa11df0b2afed6c5c600f5c717df60b6c5cdd11f6c5c122df87fb5f87fedbbedbbedbbedbbf51df0bdf0001ff69f4c1b60b717df60b9b1b6d0df4c60b0b5e60f4c1b4c4c69f4c60f60fdb100001ff25f5dfc21ffc21f9bc6cfc5c21fdd9c5f0dededb5f9bc9fc51f21f11f9bce1ffc21f31f94f7cb5f9bcbca6fbcdafbc4e5dc4f2e5d2dac2d6acac0b6db0b6ac0b60b2dacb5fb5f0b6db0bb5f0b6c5f0bb5f0b2d60f33f60f03f2bf60f60fb5f60f9eab2d8b1fac5b5b85b43f624531ef29b15b8db5b101df18199f60b19b1b5b855f5b85b0b623d15b45b48464145b45b3c02f3c5b33f02f3c5be70df13f97fe70df02f3c5b560001ffd90001ff360001ff13fe70df02f7e4b2b33f3c2b2b8acac2d2dacac4b2bdb2bdb2b88ec42f2d32b02b8832d32b02b8313f27fdbdb13331fccf27f32dac0e2b806f03f2bf1bf327f34eab2cab4b2b4b4eab256f4e02c9e070f56f24c0026f1e035fae4b87bf37f33856f233803f531ef82d1e31801807bdf1331331170f56f3832efdf823384f1e3135f344384342c34b4143442437f3344004531ef1e070fee070f56f423430084f2e035f30e40e0304b0e034111ff0f80f80f141f41f8d3103138d1101e80001ff118d41f80f180f12af31fdb3dd1adad11ad11ad0e1ad14ac20f6acac46dbdb634631e0c4d0cdbdb0e0cdbdd0c0c2b3c1e2b4bab2cab2cababb7f02b2b0e0c3eaecf7431ef3531efa0caa2eab2cab4b2b4b0eab0c0caabaa42334531ef420f1e31413314d311437f33481f44034b34b43340170f8c4233bf1df3a3644df3135f30e4342c34b4144334 86))) (by decide +kernel)
def ZfH : List Zm := Zr Zh 256 10 [0xc280820141c048a,0xc300814180532,0xc08141c059a3e,0xc0814c0063e,0xc0820141c045411,0xc0880141805dc12,0xc0880141804a012,0xc099c141c04a012,0x7408141c04a012,0xac08141c04a012,0xc08141954045c12,0xc0814f418045c12,0xc0814c818045c12,0xc08f81418045c12,0xc4c081418045c12]
set_option maxHeartbeats 0 in
lemma Zmz : Zg Zj ZfH := capStep ZN (Zq 269 498 0 (Zb Zl 704 (unW 0xe30001ff11c20001ffe6f1eb721e193f16b247df51960df6c5c230001ff2eb35d2df1eb11c0adf7bbd2f5d2fd2fbb191df717e6f781f781f86bdfb4f93f04f71768f68f6b76c76676b776670db170743df7bba99df572770bdf17f700f83f183f722193f93f74f04f2288fe1fe1f88f6b74f1c74f3b0b6eb09b2eb0073d2df2eb000f1bb32200001ff0e1e6f181f781f72193f04f517c168f68f6bc4f6c5c442df27c01516b17ec2df17c02a86df1bb5bb119a6df17f151f83f183f793f04f1198f51fe1fe1f98f6b1c3b1b2eb02af1eb01e0001ff1eb00711bb11227b43f67b600f227b22c8f6229afc3f7be2f2203f60b689f22c3f27b7b82e2127b7b27b600f7b27b268f7b427b7b0f1df327b86bdf37b0e37b33c8f0e326bdfc3f7be2f2203f3f6f389f33c3f37b7b82e31337b7b3c2f7b37b37b3d2fd2f68f7b4b37b7b2fb07b00f00f243f43f643f43f60d5f20c8f293fe2f5af9af9af5afaecf60b89ffb2c5f2271e0001ff980df2a7a1e2352fb4f68f2fb246f0e20b1b6022093fe2f9af9af63f6b03f71b21c3b4cf14cf78b0001ff1b20702122323268f12146f112d40001ff85f2011063f6b63fa6f163f1c154f117bb0001ff85f10705e14ac2d6acac46db0b634632d3430b6db0b136dbf0b14f32dac40bfd031ef34b0df33e2babab2bab0e2bab2b0eab2b0eab4b2b4b2eab2b0eab2b0eab2b0eabdb5b85b62829b18199f6ad19b1b85b0b623d145b84624145b23f5b85b62881f29b181c8f60b193f9b1b885b0b60b6289f7c1fb9b7b1b8862f5b0b60b652f23d7c1145b846241445b442c5b960001ff11541f5c1183f51221521520e107f0e176ff4f1511f115111f22b22df115110e515151b11dfcce60001fffaffb7bcc4c64640fdbcc4db4ccc6dbddbc49bcd5fd8fddcc2122dfccd8ff3f0e60f03f60f60fd8ffafab 84))) (by decide +kernel)
def ZfI : List Zm := Zr Zh 256 10 [0xc30081418045c12,0xc7c081418045c12,0xa80c081418045c12,0xfc0c081418045c12,0xbc0c081418045c12,0x980c081418045c12,0xc08169c045c12,0xc0814c0045c12,0xc081640045c12,0xbc0814c81c045c12,0x7408141c045c12,0xac08141c045c12,0xc280814185c12,0xc30081418049c12,0xc0814c0059812]
set_option maxHeartbeats 0 in
lemma ZmA : Zg Zj ZfI := capStep ZN (Zq 269 498 0 (Zb Zl 726 (unW 0x5b85b62881f29b18199f66b193f9b1b885b0b60b623d7c19b9b1b1b085b5b0b60b6023d7c0145b846241468f5b445b5b1111f11f183f12207f1193f15115111f27c130001ff17c76ff4f0011230001ff27c06d2df17c01922df0e168f5193f511504f772711704f711511504f78be2f78b7e2f7be2df18b175155247df504f77151575b83f8743f7284c7a4f184c773c0001ff1e1fa4fe6f04f85b8727c1a4fa4f7b70b64c727fd0df3d4c4c1745b5b84424145b447b7f30001ff5b85ba4f282a4f1807bdf12332df126bdfa4fe6f04f85b8f6f2f6f19da4f7be6facf1bf6ff6f3213f13ff6ff6f115b45b8c2f442414d2f5b4b4c2fc2f7b5b0631ef4c7733adf5a6df83f781f5a6df70bdf770bdf74f04f725a6df33adfe1f74f674f7adfdf6adfdf5a6df05a6df201e0df27084bdf5a6df237bc0f177277c0f1181f776b193fc0fc0f04f14e0df1727c1fbc0f3b70b665f70719fcd0df65f7c071f27dfc0f17720e1c0f11fb75b81f8772881f77c1881f799f76b193f3deb04f85b83d727c19beb1b70b6cd7073c0df3dcd7c0745b07bdf84424145b445b75b47724717f1481f776b193f17f950df04f45b472950df16c17f5c70b6950df70713f13f950df950df074bb0e4bb4bb4bb4b4bb71b2adf17f7700f00f283f151f51f175f83f93f93f16b93f1510c0df1c3b9b2eb2db1eb11c2fc2fbb81f5117f7cd7770bdf17f0e76b93f04f77c76676b771c76670dd9707bb17f86bdf3717f1cd17f775f7229a6df17f117f6b93f04f17c7c1c1c17f6b17f7ed21ef1ced21ef3b9b97c09d2df97c01bb17f16cf01df0e17700f00f20e16b93f04f51380df1516b171c3b9b2eb38d2df1eb1f67df17fbb121e15bb17532dfe6f783f736f0e793f76b17179b766707d2df17077d0df7bb1717df5711c20001ffe6f183f72207f7193f16b1517c7c76ff4f230001ff27c06d2df17c017d0df1bb151 87))) (by decide +kernel)
def ZfJ : List Zm := Zr Zh 256 10 [0xac08141c059812,0xcac08141c059812,0xc081418b8051412,0xc08146018051412,0xc30081418051412,0xc0814c0051412,0xc08201d280412,0xc081419740412,0xc0820141d740412,0xc08143418640412,0xc08201418640412,0xc082018640412,0xc08201444640412,0xc081444640412,0xc08203c141c640412]
set_option maxHeartbeats 0 in
lemma ZmB : Zg Zj ZfJ := capStep ZN (Zq 269 498 0 (Zb Zl 719 (unW 0x721dfbcfc30001ff66a2dd81f01f10f2b62fde0001ffaecfc2f10fc2fc86dfbcf18f1df0e16362e10c4d0c11b0f2e16600e1018b6b16b0c6b0e0c1e1c2f160e1143df6b16b621df6bcf37f1df36d1f6260e0c3b0f370e60036003308b8becf66b0c3c2f671f63c86df6b8bdb421dfbcfcb930001ffcb55c65c6db6c353cb53bcbcb5c32df566edcbcb50cb8b8b6b58b6b0c0c6bcb5bb5c2fbb6edbb5bbc86df6bbbbb321df6bcfcb7d0001ffcb6320df626363cb3bcb70e600ad0e600cbcb08b8b8ffdf66b0ccbc2f6ad6bb6bbc86df6bbbdb350001ffbcf14f1df1620df320df510e0c4d51f1130f0e101150011001fc8b110e0c8ba6f16b1c2f5ad5dbbc4fc86df6b1221df72b81f7a10df481f481f481f81f310df17310dfa9f7310dffb7babab462f62f466400c04ecf210df210dfaba2b4b62f62f2baab181f5773781f711581f7153b76707150717f6b157c32df76b16b156b75bb1577bb5bb15bb75bbdb021df830001ff2bfb7b600f7b717df6030001ff1e0c8f2e082e060f03f1e60f0e02b03f03fa01e2bc2f2b4b2b52f3e2bc86df52f03f2b3debeb1beb1beb1beb7ceb99f1b6b1bba6df1b3d1be2f85feb0e1b7c7c8eb1beb0b61b1b0eb3d1b02eeb1beb7ceb3deb5b1b4ebbcebf4f1c3b3bf4f83f1b9c7c07feb7cba6dff4f7c7c6be2fe2f0e7c15f4f6bf4f6b15f4ff4fd20001ff9f4f0af0001ff9f4f0f4f5cf4f6cf4f1f4f5bc79f00f36feb1b75f1c75f3b7c9cebba6df79f3a0dfe2f1bf3ff3f3a0df6b1afdf11afdf70b679f0aa0001ffeb79f006bdc0b4f79f6c379f179feb51f07feb7c75f1c75f3bba6dfebdce2fc9f25febc9f6b172af7eb085f0e42dfebeb006beb6c1eb1bc5b85b85b43f43f6243f43f6200f00f0b9b19c1c8f0b93f93f9b1b9b1b9ba80b60b89f9b1b9b7b7b1b9b1b9ba7ba85b0b60b7b3d145b45b00f68f47b5b85b43f62800f00f0b29b181c8f60b19b9b1b885b0b60b6289f7c19b9b7b1b885b5b0b60b6223d7c1145b84600f241468f5b447b5b 92))) (by decide +kernel)
def ZfK : List Zm := Zr Zh 256 10 [0xc083c141c640412,0xc0838141c640412,0xc082018b80412,0xc300814b80412,0xc082019540412,0xc0815f4180412,0xc081434f4180412,0xc082014f4180412,0xc0820f4180412,0xc08143494180412,0xc081494180412,0xc081458180412,0xc081448180412,0xc081434dc180412,0xc0815bc180412]
set_option maxHeartbeats 0 in
lemma ZmC : Zg Zj ZfK := capStep ZN (Zq 269 498 0 (Zb Zl 776 (unW 0x41f13b1e08bfc3b3b11cd2af0c0ca9f4e00c0e0e1ffc3b3b11e1f98fe1fe1f452df0e0e1f0e013b110011d2fd2fbb5cc4f0011e1f5cdb77f21f30f9352dffc985feb3b3b7afdc130f8b8b30f0951fdd2df8b51f51f0e1fe1f252df85f7afdce1fe1f06ba6f85f98f21f5c21f5c15dc4f21fdb160001ffd00001ff1cd92121c93b052df01a8fcd8b68b8b4d8b9d2df9242df16d2df1cd193f8b6b04f18b16b8b8b6b0c8b6b6b8b8b6b6b17d0e1211ad912dfbb7dec2df17d116bdb560001fff00001ff1cd1e01cdc3b23f11a8fcd0c0cf42df1e051f007f0d2df0e00c0e0dcdca32dfc9f11cdcd7e2df04f0001ff4e01bc110011bbbc0011bcbc110001ff1cd772dd771ceb3b78b6cd7070d51f107fcddb178bcd8bcd0793f6e0dfeb04f158f17a8f720cd0cd6b7a8f11eb181f77211bb70e1eb640001ff0d110001ff0d90deb942df19a8f7a8f2fc30f8b8b0d051fa60001ff0d98b0d8b0e1f5e2df1ba0001ffa8f200d06ba6f1c9f81f1b12df0deb15dc4f1dbc21df600001ffcbcb55c6c5c50dcb53bcbcb5342df565edcb6c5c0506c5c57ccb56bcb905bb5bb5edbb286df0bb05bbb21df99a0001ffcbcb6c5c526c050cb3bcb7665adedad6050c0c0003f00cb6bc4f5adedbb50e0a86df00850001ff9400001ff116c5c51cb090130f1100c115ad8b1c4f01c4fe1f19018b16ba6f0e05ad5dbba86df001181f57734cf77153b76707151f11571507dceb581f7342df73156b7115115772105bb751151a21df1b5c2e3b21b1a6df3b1e083f4c0001ff83f0e03b3b298f00e1fe1f9cf0e03b3b3235c6c5c00cb0e036c6231ef551f51f1107f5cd72e007f0e075f00dceb511507f7042df00a90001ff00d2df005151507f5171e051db821dfb10001ff27723f770007f042df0075f1c75f0e0dcc9f27007e2df0fa0001ff0e03bc377022dfbc00cb0e03bcdb910001ffbcf4ba0001ff4fb7ba01f4a44d134e0f881f481f4b44b2c02c40408c4334c2f4b2c40f2c899df40f4bcf01faf1df01f1dfb7b36f46a4a481f4d1201f030df881f481f4b01f4b62f701f01f201f244a644df01fc2fc2f81f4bc2fc2f2c143df10f01f 98))) (by decide +kernel)
def ZdW : List Zm := Zr Zh 256 10 [0xc081694180412,0xc08168034180412,0xc08f81434180412,0xc08801434180412,0xc4c081434180412,0xc28081434180412,0xc30081434180412,0xd38081434180412,0xc7c081434180412,0xa80c081434180412,0x6c0c081434180412,0xfc0c081434180412,0x22c0c081434180412,0xbc0c081434180412,0x980c081434180412]
set_option maxHeartbeats 0 in
lemma ZjZ : Zg Zj ZdW := capStep ZN (Zq 269 498 0 (Zb Zl 737 (unW 0x90001ff8a1df146ffc1100f00f0151db166f1c3b511c28c0df2151f51f075f51f83f183fe1fe1f16be1f18c0df2a6f0e1c2fc2f181f56cfc1c4f17b1df9fc10d70bdf00966fc8bfc8b1cf0f3b927609051f9fc8bfc6be1f290a6f0015dfc86bdf36cfc6cc4f3e01dffc6b1df9fc142ffc0dfc0c74f352dffc990d1c1c9951f9e1f0d99a6f97c15dfc5dfcfc6cfc6cc4ffcdb9fc10d75f00c01c1cfc8bfc8b1cf0f3b910d1c0909a6df009fc8bfc6be1f190a6f0015dfc16cfc6cc4f155f7a1dffc10dfc074f1c1cfc0fc01cf0f3b850001ff810001ff6e0df1e8bfc0fc051f7bfba6df8b6b9e2df0ee1f8b8ba6f8b6b1d2fd2f5dfcfc6cfc6cc4ffce1f011df155ff8f1e100f00f01515c121f1c3b51cbcb3af3151f51f051f1e1fe1f16be1f13af3a6f11f67df5d1135ad5dbbc4f1e11b1df911290001ff30f1936f0091b6618b18b5a42df79609051f1e1f18b16b190a6f0015d11717df505f91c4f10b1df911290001ff30f110c985fca0001ff190a0df29251f1e1f192a6f0e15d115ee0001ff91c4f1fa1df911290001ff30f183f00c09f4f1518b18b5842df193c0df09091e0e1f18b16b0e191e015d0e15b70df911018af4a1df1130f106cfc90df1510105db1642df1e8b51f101025f119e2df8b8b16be90df28b8b116b115b90dffe0001ff1c4f118af720001ff420001ff1197f30f121f106c5c151db1b42df51cbcb27f351fc4fc4f103e2df11e1f0e16b127f3a6f0e1287df115ad5dbbc4f1d2fba1df0d21f46ffc12560001ff30f901c3b3b30f1cd70d810001ff30f93b730f3b70d251f51f10d7bf30f90e1f18e2df30f952df6b0d2a6f163f30f21fbf2df30f15d15c21f6cc4f18cf1590001ff91130f1186bdfb4f6c5c576618b18b609051f1e1f118b16b90a6f00743df005ad5dbbc4fa99df1c60001ff19a1df91130f181f181f10cfc21f51cbcb9351f1e1f193a6f115d5d1c4f141ffc3bfc3b9dc0fc3b3b19cd85f8b68b8b4d8bfc3b3bed2df985fe1f8b6be2f8b6b8b8b6b0c8b6b6b8b6b6b5c3b41f5c41f5c141fbb5cc4f41f5c8b6b 95))) (by decide +kernel)
def ZdX : List Zm := Zr Zh 256 10 [0xc082060180412,0xc7c0860180412,0xc0820c8180412,0xc0aa014180412,0xc083c14180412,0xc083814180412,0xc09b414180412,0xc4c082014180412,0xc28082014180412,0xc30082014180412,0xc28088014180412,0xc30088014180412,0x98088014180412,0xc090814180412,0xc09c014180412]
set_option maxHeartbeats 0 in
lemma Zka : Zg Zj ZdX := capStep ZN (Zq 269 498 0 (Zb Zl 729 (unW 0x8d46f1c75f1775f075f1c3b77224cf77f0fcd67071c51f51f11cbf17f0f85f071c8d1cd7160001ffcd6b7890001ff720d118d6c8d1711bb7720e16c8d1c1c78b1c3b7774f8d7dc70bcd67071c8dcddc7190001ffcd071c8d850001ffcd7f0fcd6b7db763f0d63f1c8d6c8d8d718dbb776c8d6c8d6c5531ef700f00f219a9df746f7f0f77551f51f11b2adf546f775f175146f5b2adf7f0f7c60001ff72115c2fc2f15c5edf546f7157715150e13b3b1b2adf1527224b0001fff4f201cd7110163f1f40001fff4f0d0d115c2e150e13b46f152724cf2b0001ffc90df223e1e2f04f763f060001ffe2fe2f6bc82dfe2f4e151231df9221b3b283f9f4f6569c29c5162df29906500c00c50e007f0028b26b203f009cbed2bb35b70df9250131dfcc223bccc90df6560205062df2cccc265602052202f3f8b76b03f8b6b2cbbb5b90dfcc252031df91fb10001ffcbcb1b3bcb5c6c5c656262dfcb91f526c36560cb053cb03cb6b03f33cb287df7bb5adedbb5bbd2f41f23b8b1c3b3b12cd9b1c0e000f00c9b0c4e00c0e01c3b3b2e1f88f9b0e0e1f0033b3213d2fd2fbb6c000f0e036cdbc00001ff0e1df2cd1cdc3bd50001ff120bcd000f0db000ca9f0c5e00c0e0dcf3f3a0df2cd3a0df582df3e03bc3213bbbcb4f1e03bcfd1df21b71ceb3b7600f236f0b6678b0b66079b2db279ccd079beb062df270cd6b70b62a8f22abf281f712bb7b4f61e2abf181f57153b76366766070e1571507d50df79f581f7156b70b63115115705bb76215a99df151f21df0b5c0e3b70bdf3b74f63b600f0b9b5e00c0e074f3b3b288f9b2e03b3b32600f5c00f6ccb2e036c600f00f119afdf536f79b3e036f1e09beb161987df536f7682df1e051b4f615847df536f70717df0e051e21df0bed1df27600f0b1671c5e00c0e09b1b27582df2e03bc37b4f60b0bcb2e03bc 85))) (by decide +kernel)
def ZdY : List Zm := Zr Zh 256 10 [0xc099c14180412,0x740814180412,0xd900814180412,0xde00814180412,0xc28f00814180412,0xc700814180412,0xea40814180412,0x6c0c280814180412,0xfc0c280814180412,0xbc0c280814180412,0x840814180412,0x30840814180412,0xc30840814180412,0xdc40814180412,0xdf80814180412]
set_option maxHeartbeats 0 in
lemma Zkb : Zg Zj ZdY := capStep ZN (Zq 269 498 0 (Zb Zl 676 (unW 0x115f0f3b1183f5b2adf3b113e083f0e075f1e051f51f0083f051f51f00f0f3b156b11583f1f90001ff0051f005115c2fc2fbb51583f51e05141f0f0ff0f3bf0f3b83f83f75f13b018d85ff0f23bf0ff0f6f0f4d212f0f73adf3b0e1cd1f0f3b260001ff96b7c17c630001ff920c0001ff911f0f3b11bb5c41f0e1217321ef115c0e1583f83f5183f83f012212da0001fff4f2020e1007f11db0001fff4f1f30001ff260001fff4f1630001ff0c0001ff5115c1150e183f511521ae0001ff22520e107f1e15340001ff1e50001fff4f151630001ff22fd2df0e1541f1155110e51515141f83f13bf0ff0f3b12f0f1151f1f0f3b1020001ffab0001ff1b251f960001ff113b41f0e120e15c2665ddcc223b5270bdf2262602202cce2fe2f6be2f04f77ccce2f25223286bdf0e15c50001ff6cf113b5175f0e2109a6df0e1016cfe2fe2f6be2f04f17c7a0001ffe2f151e18e0df11c5f0ff0fdb1cf0f3b33f5c60001ff6cfcdcc274f1bdc6cf123fdc310001fffa7df8b6b8b8b6b8b9afdf0001ff5d2fd2f390df5e0df39f6c1153b153b123b650151afdf1e15011518b6b156b6b56b6b8b8b6b16b5115bb551afdf5515156b41f8bf0f3b3bf0f3b1f40001ff8dcdf0f74f3b0beb0001ff61b0660001ff1bcdf0f3b28fda0001ff0450001ffdbcdf0f3b3ba50001ffcd63fa20001ff1b9af63f8e2dfa30001ff63f5cf0f3b141fbb5c41f5c41f5c41f5c41f5c0e10e512124b0001ffc90df223e111fe2fb50001ffe2fe2f6b04f163fca0001ffe2f3e150e153b154cf100fe08b6b156b6b56b6b8b2e05115bb554cf51e056b1153b1157e0001ff102fe08b6b156b6b156b6b8b00a6f08b005115bb515151e056bb40001ff80f13b86bdff0f3b13f0f0e1f0f3b1320001ff8b0001ff1b3acf180f13b1c2f1130e1d2f5c8d1c2701c3b7600f00f2236f0b667f0f0b66071c2eaf27bf0dfcd071c8d2cd7272dfcd6b70b620d228d6c8d2712bb7b4f61e26c 90))) (by decide +kernel)
def ZdZ : List Zm := Zr Zh 256 10 [0x6c0c300814180412,0xfc0c300814180412,0xbc0c300814180412,0xd380814180412,0xac0814180412,0xea80814180412,0xc304c14180412,0xd9014180412,0xc302814180412,0xc08203c180412,0xc0868180412,0xc0820a4180412,0xc096c180412,0xc088020180412,0xc4c0820180412]
set_option maxHeartbeats 0 in
lemma Zkc : Zg Zj ZdZ := capStep ZN (Zq 269 498 0 (Zb Zl 684 (unW 0x33f531df002dfcbcb555f3bcbcb55c5c6c5c6542fcb5460001ff6c3cb50cbb92df536c5ccb56bcb5960df27f3cb5bb287dfedbbbb5edbb5bb5d2fbb831df1b5c46f3beaf3b73b3b71b70b3b673b70e3b0d728f3b073b3bb6f7610001ff3b6b70d63f0e3b5c5c71f0001ff3bcb3bbb775c6c5c6c5c6c41f1c3b63b60b1c3bcc0001fff32df8b6b8b6b0c66b8b6b1c3b41f6c66c41f6c8b6b431df0b5c0e3b70bdf3b0e600f0b9b0e3b9b3b3bcc0001ff530001ff9c3b03b9b3b3b982df88f9b3b6b3b7af88f3b3b5c6c600f5c00f6ccb3bbb3b5c6c5c6cfcf0b3e1df9b1b60b60b9b1bdbcd8b6b8b6b0c66b8b6b9b1b3c0001ffcd60b0b442df05f8b6b331df0b2e1df9b1b7600f0b36f0b661c9b3b79b1bdb0d79c0d079b1bdb25f726f23f6b7a8f3a0df9babfdb81f7b4f60b0bcb1c0001ffbb70dabf140001ffabf151183f51500152251500e1507f101060001ffe2f7c504f16b1030001ff2e2f226f14e2df115151510e5151511e1df1cf0001ff5e08b6b16b8b00a6f08b001bc111e016bff1df1541f5c1183f511500153351500e15010176ff4f51151830001ff333e2df0e1515287df1bb551515c0adf0e15f0f3b1159a9df3b11f0f1e000f00f0e000f00f0075f1e051f51f0083f00f0f3b156b1583f19b1e05115c2fc2fbb559a11ef5000f0e05141f13bf0f63b600f2f0f0e1f0f3b1950001ff0b62260001ff113b11600f20e15c115f0f3b115122654d150e151290001ff7c510a0df2e2f2115115ad1bb1e5151512665bf0df922f0f3b25db9283f70bdf0062002007f0097c27c29952236c22386bdf0e15f0ff0f11f0f3b152af9183f83f75f3e073adf0007f0097c17c19950e16c0e17321ef76f11c5db76fdb1cf0f3bb6f83f83f5cd83f9074f1b9cdc9007fdcdcba6dff4f7c23f93f93f6b360001ff93f730001ff93fe1fe1f2e2df5d2fd2fbc76f76f6c76f6c76f 86))) (by decide +kernel)
def Zea : List Zm := Zr Zh 256 10 [0xc280820180412,0xc300820180412,0xa80c0820180412,0x6c0c0820180412,0xfc0c0820180412,0x980c0820180412,0xcec08180412,0xc0814e80412,0xc0868e80412,0xc0817740412,0xc08201620440412,0xc081620440412,0xc083c14440412,0xc08a414440412,0xc4c082014440412]
set_option maxHeartbeats 0 in
lemma Zkd : Zg Zj Zea := capStep ZN (Zq 269 498 0 (Zb Zl 655 (unW 0x341df91f102df331bb0f3d1f24fd1f6168a2df391f12602306e01efcbcb336b03f0e3287df73171f71f3d2fd1f0eb0f10eb0f66b0f60b660b0f9bb0fb0f85f85f0cb0f0b0f63b0b9bb0fb0f85f88f0b0f6bb0f60b7af88fb0fb0fd1fd1f1b0f71fb0f62ed1f8e1df21b7e3f9bb0f76236f0b6678b0b66079b2db270ca8f0760b29b1bdb2705a2df6b762a8f221b281f71271f761e2070df5c1df1e11e011b0f2e1000c6e024fd1f1100110c1c4f001e10698df0a86df0e011241df93e0001ff3324fd1f1223b0f376610c0c300c0c00cb0003f0030cc4f171f71f3698dfa86df0041f13b6e04d08b6b16b1e013b111e016b53f0b7e1df9b1b60b60b9b1bdbcd8b6b8b6b8b66b8b6b9b1bdbcd60b0b2a2df05f8b6b6e1df11b7e04d08b6b16b8b1e01bc111e016b41f6f0f3bf0f3b60bf0f3b31fcdf0f3b0b60b0c0001ffcdca0001ff232df5cf0f3b65c41f5c41f5c41f5c141df9b6c46f3bd82df3b6500f00f9b1c1c3b59b1c50275f1c3b83f521c56b1c1c3b50c0df8c0df2cb5c2fc2fbb553b581f556c6c5256c041df9b6c1c1c54f1c75f1c3b61c9c1c1c9b3b99b1a6df3b00901c1c03f03f6b1c1c3b392df7c90cb1cbb1c1c6c3b3e6c06c6cf31df9b6c1c1cf8f1c1c3b61c9b1c1c9b3b1b9b1c1c01c1c3b992dfdcba6df8b6b6b8be1f6be1f8b6bcb1cd2fd2fbb1c1c6c3b4e6c8b6b350001ffcbdd9bcbcb55c553b6500f00f5ccb1c3b59bcb50cb1c3b53cb56bcb1c3b5380df3af3f67df3bbbbbcb5bb5edbb5edbbcb5bb33f731df5e1df1c511f3b11f97f83f50d926f659c952c0001ff0d9007f720001ff001e0001ff7c0a0df58bc10001ff6b7c2f0001ff57c3c0df905b9fcb5edf00001ffbb59f0001ff0e5222dfb9f505b9f33f631df4e1df1c53b33f531fcc42f65db31f5dbd60001ffcbf20a0df502bf0001ff528b03f6b8b8b6b6be90df8b6b5390dfcb5bb1e5122df390df5256b 87))) (by decide +kernel)
def Zeb : List Zm := Zr Zh 256 10 [0xc28082014440412,0xd8c082014440412,0xc088014440412,0xc4c0814440412,0xc280814440412,0xd8c0814440412,0xa80c0814440412,0x6c0c0814440412,0x3780c0814440412,0x980c0814440412,0xc08177c0412,0xc081780c00412,0xc088014c00412,0xac0814c00412,0xcac0814c00412]
set_option maxHeartbeats 0 in
lemma Zke : Zg Zj Zeb := capStep ZN (Zq 269 498 0 (Zb Zl 680 (unW 0x5b885b5b085b5b43f43f662243f43f6602800f29b1b119b1b018199f63b19b1b1beb9b1b1beb85b0b623d1445b5b445b5b84600f24145b5b85b43f62800f29b18199f6f0f19b1b85b0b623d145b84600f24145b5b46f5b887228743f43f67071b11873d1b0799f73b11beb870b2df1b1b71b720d140e5b845b5b445b7424145b691df3d3d10d1e09b91b3d8181fcd81f0d99f099f1e051f03d0099f0e0e1fdc7c658df17c3d0658df0258df0e01bc110041301df3dbcbcc4f00658df1bc41f13b5e043f04d0f0f3b1cd0b1e01f27df3b111e015c146fb0f116101221e151f51f016d01ef115a01ef4e16b1e3fb0f11221e1c2fc2f2e181f4e124f11dbe3f6d01ef1b0f000c006d01ef0e09a6df5e0e3fe3f0ce3fe3fb0f17c1e01171fd1f124fb0f111e01d1f24f1e3f9a2dfe3fe3fb0f6e3f0e3fe3f74fb0f1b9be3fe3f0e3fe3fb0fdcdc0e8bba6df8b6b6b8b93f6b8b93f6be1f8b6b1e3fd2fd2f71fd1fd1f24fb0f24fd1f24fd1f24fd1f8b6b211df5e16101331e107e16b1d1fb0f113311f67df71f3e137e1da2dfb0f115a01ef111e00c00d5f0e0587df3e0dc7c110c1d5f11000a0df001e171f0e16e01ef111e02e1b0f0e1226104e101d5f2e18be2f6b04f16b6b8be2f6b116bae16b202df0e1c5fb0f0e1d1f1336104e1016e01ef2e124fd1f116b0e1332e1287df5e1d2f1d1f46fb0f11722770bb0f6707b0f0e17ddb0f0773b1b0fb0f17f20001ffb0f6b7720d11b0fb0fd1f17df2dfb0f1171f7720e1d1f541df9221bb0f25a01ef985f6160c20c17a2df2900c00c2d5f587df000a0df0020c20cd5f03f009371f226e01ef1422df92441dfcc22b0fcc85f61602016a2df2cc6020220d5f0e8bf3f8b76b03f8b6b2321322dfcc2 80))) (by decide +kernel)
def Zec : List Zm := Zr Zh 256 10 [0x6c0c0814c00412,0x3840c0814c00412,0xc0820c00412,0xc0817880412,0xc280816400412,0x740814601c0412,0xac0814601c0412,0xc700815501c0412,0xc088014781c0412,0xcf00814781c0412,0x6c0c280814781c0412,0xc280820781c0412,0xc0820781c0412,0x99c14c81c0412,0xc0868c81c0412]
set_option maxHeartbeats 0 in
lemma Zkf : Zg Zj Zec := capStep ZN (Zq 269 498 0 (Zb Zl 613 (unW 0xb4c21beb5a6dffb74f60b60b821d21b0e260b29c21b274f1beb2eb60b9b1ba248f22eb2260b0b421b1e2eb0631ef33adf33adf66733adf33adf667227227d5f2727600f200f1e24c774f4c7600f4e2727b4f65e2dd741df1bf8dbcc00f9b2df888c00a3e0c8f3e08cf3f8c8ecf8c0ecfecfa0ecf004bc84b4f4622dfbc1e048cdd641df1bf8bb2df00f0e8088ca80d5fc8f22f3f8c88c03f2a284b4f522df8dbdbb7f00f00f3dbd274ffa7df8c9afd2f288200f00f294fde0df208bdbd27bbdbd207b082120d5fc8f22111f54f8c9a0df11fe0f7b89f23242b4f47b246f2800f00f236f84cf2af980df20fb7b4cf84cf79cf980df207b01d5f20c8f221980dfc5f8c84f1d7b89f223242b4f47bc3fc3f7b2980df74fdb4d0001ff1bc3f7bf5f1da01df0c8fd20001ff3da01df7b980dfe60001ff9af3c9af9afc3f3b01efc3f37bc3f7b228737f6236f86837f27b721d5f87600f200f1221737fe0f84c7600f24c2df2272142284b4f62447b74142302df3823336f8389d37b33181331331137fe0f82333c2df1e313438c2f4434b47b3414d2f31fb13b0e1226104e1015a01ef2e1bde2fbd04f14e0df12e2f23b01ef0e1f27df0e1fb6e15b85b6e04d09b1b85b1e045b841e045b0b9e1df81b60b881f0b9b08099f68b09b1b83d3d041b8460b0b4043ddc81cd9b11b5e09a6df2e099f0e09b93d9b9b1b17c9b1e041bcbc1bc111e01bcdc89bcd9b9b1b61b09b1b74f1b1b0e9b09b9b1bdcdc99f1b8b9bba6df1b3d1b3d93f3d9b1b93f9be1fdcdc49bd2fd2fbc9b9bdc1bdcdc1b9b1edc 72))) (by decide +kernel)
def Zed : List Zm := Zr Zh 256 10 [0xc0822ac1c0412,0x88016b01c0412,0xc083994141c0412,0xc0838f8141c0412,0xc09b690141c0412,0xc0820383c141c0412,0xc0978203c141c0412,0xc4c08203c141c0412,0xc2808203c141c0412,0xc28203c141c0412,0xc283c141c0412,0xc0820b4141c0412,0xc08b4141c0412,0xc083910141c0412,0xc0a88141c0412]
set_option maxHeartbeats 0 in
lemma Zkg : Zg Zj Zed := capStep ZN (Zq 269 498 0 (Zb Zl 559 (unW 0x56fa0fe0f0a0f7be0fa8c1d8ca0fe0f4c1b8ca8c08ca0fe0f4ceb4d4c0eb1b462dfdc1e8c08ca2e8ca0fe0f56f79f4b56f2c79f56f79f56f79f8c8cdb371df4cdbe0fed0001ff4c030df81d4c7bdc8c0ef0df85f64f0320001ff240001fff3feb0f3ff3f8cdcef0df4c7bef2dfe0f440f800001ff4c620001ff2b8470dfebfbeb7beb2c810f10f91f3883a2b4b2b49f3834d49f033262df3570dfeb8eb2b2b4b2b2b68f349f31e2b287df10f81f2b4b2b2c10f2c3e2bd2f2b040001ff91fdb700001ff702df2b470df91feb810ffb7bab68a2b91f2cf91f30c0382df91f49f2ba03f3270df2b287df781f2b10f10f2b2bab10fabd2fb00001ff8030df4cec1dcc26828c8c216f2881f2d5fec22062df28c04f8c8c04f04fa1d8c04f2508df8c244c881f441d424248ce41dfccae1df030dfcc4c6868c68c8c81fcc2cfcc2d5fad0001ffcc16ff3fa7a03f28c16f81f4722dfcc4cd41df81d88c8a2082df7a03f4cc41df700001ff1b810f0e82f72df03ff6bdf10fabe40001ffb41df700001ff81f401f10f442e72df03f81f10f7850001ff271dfcc8ccc8c8c8a0001ffe30001ff703f4c4c230dfe6f9b29bfb7b729b4c1b081f9b2af0df09be6ffb2dfe1f0e1fe1fa4f2e1f2d2fd2feb37bdbd50001ff4a0001ff44fb7b401f4e0f844b44b8c8c4b4f4abb4fb4f4e0b4f0b4ff3f448c48cb4f0b4f04b2c743df00a99dfdba50001ff010001ff4402df470f79f401f4e0f844b44b35f40f442b5e0f3f448c48c00444b35f40f40a99dfd2f5531ef36f89a9df8737f779a9df89a9df8737f27d5f8727700f200f1251f51f118b2adf737f7700f1e21c5edf84247b4f4247b241429b2dfb7bfbfb7b200f9b0083e0c8f3e0fb03f7b2e1f88f003f03fa0e1f007b7b37b300f2d00f7b1e037b 82))) (by decide +kernel)
def Zee : List Zm := Zr Zh 256 10 [0xc28082038141c0412,0xc082038141c0412,0xc09d038141c0412,0xc4c0838141c0412,0xc280838141c0412,0xc7c0838141c0412,0xa80c0838141c0412,0x6c0c0838141c0412,0x1d40c0838141c0412,0xbc0c0838141c0412,0x1840c0838141c0412,0x980c0838141c0412,0xc0a24141c0412,0xc0b8c141c0412,0xc4c0868141c0412]
set_option maxHeartbeats 0 in
lemma Zkh : Zg Zj Zee := capStep ZN (Zq 269 498 0 (Zb Zl 614 (unW 0x261df91f500001ff481b1b8ecfb7b4b4b810f891f8891f20e84c820e8221212782df228aab8824a89df844b2c91f2c44d2f4c2a4fe6faa4f7be6f021d0ea4f0e2a4ca4c02a4f0e24d4c0229b2a4fe6f2a4f0a4faa4f9b248f22e6f224b2c2fc2f2ceb2e2ebdb461dfef0001ff2b84cfbd4f7b4c8810f4c00800a2b4b2b1e04d5e0d4ff3f270df84c270df2b2e01e2bc2f2b4b2b2c40f2c3e2bd2f2b55f3f0001ff446fe0f1e88c88cfb7b0e801e851f51f021288c88cf3f8228c2fc2f481f47b100001ffa0f55ff71dfd4f8eca0f1ddbe0f1c2dfbd230dfa0f00f00f074f65ffbdca0f0a0f00edcf3ff3f75f4cdcdc440fa0f40fd4fd4ffb55fbbfd4f81d66a0f8ca0f8cfb7b265a6df00cc6e0a0f8ca0f8cf3f700440fbc37b55fbbf4c81d1dfbfba0f8ca0f8cfb37fe0f4c21d0e0ec0e051f51f075f0e0a0f8ca0f8cf3ff3f75f1d00440fbc3fb55fc71dfd4f8eca0f1dfbfba0f03c0fb3c7b0c2dfa230dfa0f00f00f074f65fa8ca0f09cdcdc7b9df1e8cdc4d2fd2f40fd4fd4f7bb00001ff455ff8f4844b4b47b7b4cfb7b401f404ab4403134f3ff3f8cf3f433f67df40f444b44b2c33455f971df48eb0001ffe0f84cf9b1b0e88c88c868eccc036f00889e0682df00f3f88c88cec8ec803f0e0840f844cf0e4055fbbf48e0fbd4c8c88c808a880d5f212f3f8c88c2280e455f771dfa02df483c2dfe0f8ecfb7b4b4b810f88c0e808ab880313f3f88c88c8334287df844b2c40f2cd2f510001ff455f671df902df44e0f881f481fd4f4c401f4402b44040313f3f4334c2f40f40f4d2ff40001ffcc55f900001ffce1dfa0fe0f81dfb7ba684e00c0582df00f3f703f0e0440fcc40f2babf40001ff181df88c8c082cd0001ff8c03f822df 80))) (by decide +kernel)
def Zef : List Zm := Zr Zh 256 10 [0xc280820a4141c0412,0xc2809b4141c0412,0xc0b90141c0412,0xc0b94141c0412,0xc28088020141c0412,0x98088020141c0412,0xc090820141c0412,0x740820141c0412,0xc28f00820141c0412,0xc700820141c0412,0xc40c0820141c0411,0xc2908141c0412,0xe8c08141c0412,0xbc0de008141c0412,0x6c28f008141c0412]
set_option maxHeartbeats 0 in
lemma Zki : Zg Zj Zef := capStep ZN (Zq 269 498 0 (Zb Zl 675 (unW 0x8531ef8bd83c8f5f21bbc0001ff74f13d3dd5f020001fffa7df4caf5f4c63f9af3b01efd2fd2f4cbd7b0b0dfbd286831f680df2fb7b8ed0001ff680df24cf33adf0043f43f0043f5e0b2cdf0aafa26aafaaf89f42237b4cf86bdfc3fac3f7b7b27ba21d980dfc3f27b43f43f6c3f00e2c3f7b4dd80df00e2c8f2530001ff2c3f7b3cc3fac3f263ff5f1b289ff5f27bc3f7b4b22c7b27b27b27b27bbdfbbd4cec1dbd74f4c3ddcfc0001ff43fec1dbd4c3ddc3dd5fec1d3d730001ff9e0dff5f04f4cec04f04fa1df5f04f63f508dff5f63f4cbd4cbdbd4cec1dbd4cbd4cf5f4cfb12ffb1b0e3c20ffb663c3c0b665f0b63c663c0b60bfb12ffb3c7b0dfdc0b6590001ff0bdc0b6450001ff0bbc0df0bfb3c12ffb3c6c2df3b0dfd331ef0b7b0dfdc2b1efb2dfb2d62d2dfbfb6fb2dfb2dfb751df1baca7ba73c3c7b3c63c603c01bec1d1b74f6084f01b0c01ba90001ff1b0d0df292df1b0d0df7b77bfdf1b63f0d3c2bab0eac7b651df84c8e0fcc4c4caa0001ff1192dff3ff5f03f44c551df1bd02df2b87b3c3c7b7b884c1b3c7b8833c7b8313f1bdbf1b133092df1b8bf33c7b8f6f03f3f6f38bf31e2bc2f2b4b2bacac4e2bd2f2b451df72dfba7bfba4f12f771d776761d7774f77676070c07dbf7dcdb78b0dff5f3caecf763f2d2d2bab72d7fb4131ef4131ef5531ef84c8746f846f1d8777b79a7df89a9df46f751f51f25a8df46f7171d82df7246fb2adf03f72c2fc2f7bc5edf46f44ac77b351df46f4c81d1dcc1dea0001ff987dfcc1c82df7f3f03f44ce51df9b2d812ffbfb7b12f8810f4c00800a000f00f3e04d3e000f000f0fbf3f12f8e1f4c000f000f0e1f00fbfb8fb4b42c2d2cfb1e04fb2d846f030df4c030dffbfb7b030df8810febfb2882a12f02fb2824d4c51f51f02200f9b00f2fb030df8eb012fa12f12f00f23d2fbfb881ffb4b4c2fc2f2cfb4fb4fb4fb2fb3c7b2a4c8820208ec2fb2df200f00f0a220d5f2124c48f288f2237b4d2fd2f2251df7bcc6e0f4c87b0b0001ff85f982df48ff3f03f4c 93))) (by decide +kernel)
def Zeg : List Zm := Zr Zh 256 10 [0xc287008141c0412,0xc7c7008141c0412,0xd447008141c0412,0xc2a3408141c0412,0xe3408141c0412,0xdac08141c0412,0xcec2808141c0412,0xe382808141c0412,0xf9808141c0412,0xc7c08381c0412,0xc086b9c1c0412,0xc4c08681c0412,0xa80c08681c0412,0x980c08681c0412,0xc0814480412]
set_option maxHeartbeats 0 in
lemma Zkj : Zg Zj Zeg := capStep ZN (Zq 269 498 0 (Zb Zl 735 (unW 0x350001ffde1dfdbcd26f54fc5fcd29f25fb60001ffcd8b8b4d8b93f8b6b04fa7f8b8b6b8b8b6b8b6b31f7ddb7ddd7d2d2dfa12df7d8b6b9b49a7df1b1e84c81beb1e851f51f4c84c2881b9b288a84ceb1e8e80df288c2fc2f4844881f844c2e4130001ff49b482e4644c41beb1e44c44c2441b9b244a44ceb1e4080df2f67df1b3e44c444c1e4361dfe02df4889a0001ff1b0e8ec891feb884c0e8e60df288e60df0e891f660001ff206f06f88a2e806f20e4a87df84844c1e4d2f40b4ceb1beb5a6df0b0e60b8eb1deb1beb4ceb60b0b9c1b1beb9b1beb4ceb60b9b1baeb48f88f1eeb60b0b4eb1beb4ceb4ceb1e836f843f65f4c1e836f836f865f0880b08df8099f3d065f03f4c1e836f836f83d3d0441e836f84717df440446f0dfa9b3c7b9b1b9b1b09b1d9b43f1b74f1b43f43f61b09b1b00f00f0e9b1b4d9b09b3ddcc8f1b0e9b3d1b3c9ba9b3d65f9b1b9b89f3ddc9b5f0df1b4b9bd2fd2f2c9b3ddc1b00f9bdcdc3ddc2288227b868bdcc2825a6df226e90001ff2243f212122d5f450001ff22e2fcce2fe2fa04f77ce2fe2f43f658df24227b5aedf2288227b868f80001ffcc28243f33adf2243f43f6e90001ff2243f2212122d5f43fe92df22e2fcce2fe2fa04f7eccce2fe2f43f658df24227b4721ef43fdb611dfbdfbbd7be0fec1daec20fec1d1dcc74fe0f6cc06c0001ff43fec1dbde0f4d601df0601dfd5fec1dccdb601dfbdf3fe0fecec1dec1dcc9af5af3b01ef601df5af4cbde0f4bbd2c4cec1dcc4cbd4cbd4cbd0bd7bbd2bda21dbdcc00f00f226cc0243f22bd24dfe0df02d5f0e2172df2bd5afecbda5af25af5afcc289ffe0df22bdbd4b22cbd4e25af22bd28a200f00f1e2843f0e21d5f2e2fece2fe2fa04f25afe2f658df0e242511df1bac3c3c7b3c3c7b1bec1b1dcc774fdbdd1b43f1b9cf1bc01df9c01dfd60001ff1bc01df7b79af9af43f3b01ef3c0eac7bac7b3d1b3c7b1b1b0e81bf5f1bf5f8743f74f43f43f6036f1d1b1b7bf1b3d9099f0e1bf5f1b63f71b9af3b01ef1b1bac1b7b4bc717dfbdbd7ba8ecec1d74f1bbc0001ffcc23d3d9c1d5fc62df4cec1dec9af3b01efbdbd7b44c 98))) (by decide +kernel)
def Zeh : List Zm := Zr Zh 256 10 [0xc300814340412,0xc081434186412,0xc0814581812,0xc280814341812,0xc0820141c0455,0xc08141c0455,0xd0c08141c04a2,0xc08141a4406,0xc0814601e4406,0xd0c08141806,0xd0c0820141c06]
set_option maxHeartbeats 0 in
lemma Zkk : Zg Zj Zeh := capStep ZN (Zq 269 498 0 (Zb Zl 472 (unW 0x2bd51df1b0e2b47b2b2b3c77b7b4b2bac2bac2b441d777b2b2b4473c7b2b2b4713f7db1b137a9f1bfc0df33c7b2b2b4703f3a80df30d380f180f3b13b118d3b13138d2e18d3b15c1cddb1b342f13423336f434b10df37b331413313311430e434b47b3418c8c42338c3a3314380f13b620df3b13620df1e13b0e13118b6b16b8b8b6b8b6b16b37b37b27b37b37b37b0e37b37b33c8f0e393f96f7b368f7be2f2203f3a80df389f332d37b7b4b37b7b42e3135b42f0bdb5b31f13f14f5b14f0bb6f14f9b0df0bf5b0bf0b0bf13f0bf8e4b9b1b0b6db0b5b631f0b60b0b60b9b1b4b0df14f0b6db0b14f0b6b6f0b14f0b9b1b29f0bfd031ef0b4b0df0bf2bde2df1b2b05fabab2bab2b14f2babbb1df1e1f1e122100e10de2f85f10101104f17bf1e90df2e2f2151f11a6f101ce2dfbe1cd0001ff1c4f11450001fffe1df1cd1e0dc11f1cdc5f0e051f007fae2df2e01bc11001bc008cf340001ff16d0001ff0e13311fc21f110e0c151f1e1e1f3e1011000e1003e1c86df1e1143df5dbb1a6f11b40001ffee1df151f51f11f31f83f10d9010c0100994f18b94f8b9107fcdd60001ff0d3c0df900e1f2e2df7c1a6f932df6b7c26f14e2df17c3c0df90011afc4f1b22df13e2df0e101e12df1af111af 58))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZpH : List Zm := ((((ZfB ++ ZfC) ++ (ZfD ++ (ZfE ++ ZfF))) ++ ((ZfG ++ (ZfH ++ ZfI)) ++ (ZfJ ++ (ZfK ++ ZdW)))) ++ (((ZdX ++ ZdY) ++ (ZdZ ++ (Zea ++ Zeb))) ++ ((Zec ++ (Zed ++ Zee)) ++ (Zef ++ (Zeg ++ Zeh)))))
set_option maxRecDepth 16384 in
lemma Zat : Zg Zj ZpH := (Zc (Zc (Zc (Zc Zmt Zmu) (Zc Zmv (Zc Zmw Zmx))) (Zc (Zc Zmy (Zc Zmz ZmA)) (Zc ZmB (Zc ZmC ZjZ)))) (Zc (Zc (Zc Zka Zkb) (Zc Zkc (Zc Zkd Zke))) (Zc (Zc Zkf (Zc Zkg Zkh)) (Zc Zki (Zc Zkj Zkk)))))
def ZfL : List Zm := Zr Zh 256 11 [0xc08141c0410e1,0xc0820141c041025,0xc08141c041025,0xc08141c04112d,0xc08141c0410d9,0xc08141c04a0102d,0xc08141c045c102d,0xc08141804102d,0xc0814601c04102d,0xc0820141c04102d,0xc2808141c04102d,0xc7c08141c04102d,0xc08141c64042d,0xc4c08141c042d,0xc0820141c048a]
set_option maxHeartbeats 0 in
lemma ZmD : Zg Zj ZfL := capStep Zat (Zq 269 326 0 (Zb Zl 776 (unW 0x130001ff0b25fab2dac2d6acac0b6db0b6ac0b60b2dacb5fb5f0b6db0bb5f0b6c5f0bb5f0b2d60f26f60fc6f0b60f60fb5f60f7eab4bdd02f4b4b5bb1fb1f9db1f4bdb4b5bdd9db1f4b060df4b5b060df13f33f060df9db1f0e4b5bcbf8af54f13f060dfae2c5bb1f9db1f5bdb2e4ddb4d4b02f2e4bc5f4b4b4d4b9da5ba090001ffaa93df4d4dae2c2d4b1fac5b5b45bd3f0b28a21ef23d14d442f5b201df141fbf2ccf16f0df3d5b4a5b45b94f0b23d14001df5b4b42c5b2c45b0e4001df24001df15b45b001df5b42c44b5b4b0e424145b42d4ac5b45bbd25b429f2429c14d4ae0df19d7df412ccf1bd0ea31faaa7df9ca4a90df5b4b5b4b42c45b0e4a90df24a90df15b4aa90df5b42c44b5b4b0e424145ba2dac2d2dacac5b0bdbb6f2dac26f0b31f0cac0cf2f4d0cdbdbf2ff2f0c42f2aff2ff2f2da370001ffac6fc721ef1a21efa0ca0eab33fabab4bab2cab2c1eab0cababe90001ffaba2eab2cab4bb6f4b0eab0cababa256f70f08a21ef22d70fac070f0200eaf04d0ff0df070f56f2ec54f033fe60001ffa064f0335f35fdb323004b31f4b32c0300a7f30e35f323302c34b03035f38d41f8d41f42fc5f8d41f33f54f8d41f33fb7f42f33fc5f42f260001ff0ead31f5ead990001ffaead5becc0f4c5bec0e9cd6f9c9cc60001ff9cfd5ea2d0eadd25f1ea4d4d1ea5b250df62f890001ff5b62f5b250df62f9c9c62f0ea4ba4ba2ca250df62f5b62f5b62f5b62f9caa2ca4ba2c3f96f0209c020f53df0960001ff0fd1eac6fc721ef1a21efa5cfaa2d0ea5b0ea4d0ea3b30df52fdbf352f3003000ea4ba4ba2cab30df52f352f352f052f0aa2ca4ba5bb1f9db1f5bdb2e4d23f4d9da5ba94fa4d4d8e2c9d5e4b0e2c5bb1f9db1f5bdb9db1f5bebfebfdbebf9db1f5bdb0b26febfebf2e2cb92df2721ef0e2cee8df0e2c9d1e4b2c2c0e4b66f0e4b2c94f33f0bdb0bdd0cf2f0cf2f0cddacff2ff2f31fa23fa0ba0ca31fab55fab0bab0cab2afa9d31f0be80001ff0baf2f0c0b411dfa1f4b690001fff8fab9b1b0b6db0b0b631f0b60b0b60b0c1b0cf2f0c0cdd0bf2f0b0cb7f0bf2f0b9badb0ea0ca9bab55fab0b6c5f0babab6ab0cab511dfa8cf0b60b6aa0b0c60b0bc42dfbd0001ff0b0bab20fac20fac5bdb20fac5bf70df13fdbf70df20fac5bc5f42fa9f13ff70df2c3c6df2c75f2c4b5e2c4b0e2cb521ef2c6e4b2c 108))) (by decide +kernel)
def ZfM : List Zm := Zr Zh 256 11 [0xc7c08141c063e,0xc08141805dc12,0xc08141804a012,0xc08f8141c04a012,0xc0880141c04a012,0xc4c08141c04a012,0xc7c08141c04a012,0xa80c08141c04a012,0xbc0c08141c04a012,0x980c08141c04a012,0xc0820141ca012,0xc081418045c12,0xc0814c81c045c12,0xc08f8141c045c12,0xc4c08141c045c12]
set_option maxHeartbeats 0 in
lemma ZmE : Zg Zj ZfM := capStep Zat (Zq 269 326 0 (Zb Zl 1001 (unW 0x550001ff5b5b828fa4f5b5b8ec1dc0f25b84c25b82c0f1510df8e60df184cadf12571df1fdc0f06f5b8a5b696df85b806f206f12dc0fac1ddbf922df06f06f3213f13f06f06f115b462f069df1d62f4462f462f447f62f4b447f47f2c62f530001ff5b5b475b4a4f5b5b4d6f1dd6f47247c0f14d6f7510df426f5b850df17f8f1fdc0f050df4bf45b45b466f66fa5b72050df12dc0fac74b4b5b4a5ba70b6050df707ebfebf050df050df07462f44b92df250df62f62f4ee8df62f462f4b42c62f4c2a4fe6f9f5dfc0f97fc0f227cf5b7cf21d2c0f22d6f22371df2510df2a4f2fdfdbafc0fe6f4bf248f248f2ffddfffddf48fa4fa248f2baf20fbafc0f7be6f360001ff0b4c4c02822dfa4f4ca4fa0a20e0dfed0df4c4c022c0f1e25b262f1e2c0f327bc0f340001ffdbcd94f54f23fcd26f25fbbfcdfd8b6b4bf820001ff1e8b6b8b6b8d8b8b6b310001ff0b8b8b06b58f8a0001ff8b8b06b31f7d0dfdbcddd7d0df42f7d0df8b6b80f8bad6bc721ef21bfd60ba3f60babddf0c6f0c6f0abddf2e05cf0e0abddf0c6f0c6f03ea352f352f666f0b66f52fabddf0c6f0e0aa2c7f96f0e2fb57f57f02fb1e2fbd7fd7f02fb0e2f53df0e2a3fa3f2fba2fdfb96fa3f22c6f2e80df25cf2220f82fba2a2fbfb3c282e2123fb18f18f52f0efb2d6ffb2fb2fb266ffb42fbfb96f26e61df96ffb96f789df0e0d3f9e0f7bdf0e0fdfd96f6a96ffdfb96fa3f2aafabddf00b05cf00fb0e0732df4e03652ffbfb96ffb3fbcbadf1e0366ffb96f0e0d10001ff0e3fb27bfb7b3fb57f57f07bfb7b0e3fb07bfb7b33f53df1e3fb66f66fa7bfdfb7ba3f22c6f3080df35cf334b4b3fba7ba7bfbfb7b7b42e3133c6df96f52f52f3352f3352f3352f3366f52f4b34b32c52f226c90001ffc3f1e2d3f0095fae0fbf0e0fd9b1ba3fa3f26a2a3f22c6f00b05cf009b0e084e03236b30df252f23203bf0e0366f240e0560001ff0e3ddc3f332c3f21e304e300e3f53df0e3fd96fc3f3366f66fa3a3f22c6f306f35cf332d0e34b4b33a3a382e310e352f6d6df252f52f352f352f347f47f66f52f4b32c52fc3fc7f96f2296f27b22d3fd3f0bc3f07b96f27b229cc3f07bf53df2d61df2fd96f7ba3f263f30fdf30fdff5fc3fa7bc6f1bf5f1b5cfb80df220f96f7b7b82f5b82f21d28cfc3ff5fc3fa7ba7bb80df2b80df27bc3f7bc3f27be42dfc3f37b52f7b27b27b266f7b5b27b7b370001ff332236c3f33623cbadf0e0c92df8e00a3df0e0fd96fc3fa3f223666f66fa3abddf0050df05cf002d0e044e0352f352fb92df1e0ee8df0366f52f4b02c0050001ff2920001ff5e0fd8b6ba3f8b6bc6f08b1e08d0e04c1df0e04d0e03bc321e08b66f6b80f0e0050001ff1510001ff5e08b6b16b8b00d0f08b08d0e09cf3e0001ff1e01bc111e016b80f0e0eaf5b2d8b1fac5b5b85bd3f6295f5b0b29b15b8db5b101df181fbf60b19b1b5b8cd0001ff5b85b0b623d145b8463bf24145b 134))) (by decide +kernel)
def ZfN : List Zm := Zr Zh 256 11 [0xc7c08141c045c12,0xa80c08141c045c12,0xbc0c08141c045c12,0x980c08141c045c12,0xc2808141c5c12,0xc7c08141c059812,0xc081418051412,0xc0814601c051412,0xc7c08141c051412,0xc08141d280412,0xc08141d740412,0xc081418640412,0xc0814601c640412,0xc0820141c640412,0xc081418b80412]
set_option maxHeartbeats 0 in
lemma ZmF : Zg Zj ZfN := capStep Zat (Zq 269 326 0 (Zb Zl 1032 (unW 0x820001ff1cd2e0d7f0ccddf090001ff000b11ef8d0b11ef0e0dc2af1cd691df1e0a42df0f91df0e01bc111e080f0e01bcdbb50001ff160001ff2b540001ffab4ac20f6acac46dbdb634631e0c4d0cdbdb0e0cdbdd0c0c2b2b3c0e2bdd2b4bab4bab2cab2c0eab2d0001ff02b2b1e0c3eaabddf0ea0caa2b0eab18fab4bab2cab2c0eab0c0c0e5df0ea160001ff3340001ff3423395f43420f1e31413314d3113437f334d6f2d6f434034b34b4000e340170f8c4233dd0001ff3a3a93df31343418f4434b42c341592df35f33160001ff80fb40001ffad141f8d3138d0e180f1f0f80f80f154f180f10380f1018d8b18bdbf81df8b942dfdd180f1ad118f11ad11592df0ead4bd6f41dc0f24d6f2310df14d6f1310df11f120f43c1d5b4024d401c0f210df5b4210df7b0001ff210df310df210df2c4a210df8e4b2c0e4bb40001ff4b2c3f057f03bf3e0f53df0e020f0e05b0e04d0e096f60f260fdb005cf002c0a01e4b18f5e4b2c4b4b66f60f66f4b3d20f1b3c7b1e1bd3f1b1b95f4c1e1b9c1bdd1b3d1b7c4cfbf0e1bff5df1b3d0e1ba1ba3f85f4c0e1b7c7c5b81b1ba1ba1b80e1b0b61b1b01bd9f1b02e1bac1b7b1b4c4c1b3bf1b7c4c3d4c5b1b40e1b56f70fe0f70fe0f95f4c1b1b0b11ef20f0b11ef70f7be0f70fe0f4ceb1b881dfdc9c4c4cebff5df70f8c8ca3f1e8cbe8dfbe8df8c8ca0e8cb8f2b8f8c1d8c0b8c08ca40001ff4c8c8ca0a8c64f8c08c70fe0f56f70f56f70f56f56f7b70f56f70f8c8c052df8c38c35f8c41f8d3b8d3b1b11f8d3bdd040001ffff5df8d8b8ba3f8b6b8b8b6b8b6bb60001ff8b8b6b9b0001ff0b8b8b06b3a1df8b06b5c3b41f5c41f5c41f5c8b6bf42df8b80f8bad6b5b5b811fdd5b5b85bd3f6295f5b0b29b19c8dbf5b3d181fbf60b1fd9b1b5b85b0e85b0b60b625cf7c19b9b1b1b885b5b0b60b602d9f7c0145b5b8760001ff5b5b48463bf241466f5b445b5bfd85b5b84bf1d65f2825b84bf29c181957df84bf1294f1aa3f0eaa3faaa7dfaa7df0ea45b84696df84bf44241aa5bf79dfc0f1d1d5b84c2c0f27cf82510df8d7fd7f4c1c0f18d6f12b71df1fdfd5b8a5bfdc0fc0f5b85b8e80df2e80df1fbc0f3c1d642df9becec228c0df3decec115b818f18f62f445b8d6f4424145b44fb1dc0f5b7ecc0f1d7c0f79f5dfc0fdbc0fd3f77510df742fc0f2e0df0ec0f7cd6f77ce0001ff7cc0f7ac0ffdc0fc0f4bf65faafaaf70eaaf20f6c0f7ac0fa7fbc0f3c70b6aaf7071e0dfcd0dfaafaaf075b762f2ec0f774ec0ffb7610001ff0e5b41d445b5b44c2c0f242510df44c1c0f14d6f12871df15b4a5bfdc0fc0f4bf45b4080df2080df14b4b5b4a7ba5bfbc0f7bc0f542df9b4c4c3213f13f4c4c113c6dfc0f62f62f5b0e4c0f62f4c0f62f5b462f4b5b4b42c62f5b5b842fa4f5b5b7cf87d3f7295f1dec77c1510df884f5b3d18ec7fbf7ae0001ff1fd65f4c5b8a5b5b85b83d727c19bec1b70b6ec7073c0dfd9fecec0745b5b8250df5b62f45b8443bf24145b445b7 137))) (by decide +kernel)
def ZfO : List Zm := Zr Zh 256 11 [0xc081419540412,0xc0814f4180412,0xc081434180412,0xc081460180412,0xc0814c8180412,0xc08f814180412,0xc082014180412,0xc088014180412,0xc4c0814180412,0xc280814180412,0xc300814180412,0xc7c0814180412,0xa80c0814180412,0x6c0c0814180412,0xfc0c0814180412]
set_option maxHeartbeats 0 in
lemma ZmG : Zg Zj ZfO := capStep Zat (Zq 269 326 0 (Zb Zl 763 (unW 0x8d8d1cf60001ff8d0b11ef1c8d8d1c4d01c009b0df5df8d0026f08d1c8b8d1c8d0d0001ff610001ff5b0001ff9b0f60001ff080f1cad6c1c8d6c8d6c8d08d08d6c8d8d1cf60001ff8d1c8d8d1c08d1cbaf8d9bdc8d1c08d1c8d26fdcff5df8d8b8b660001fffd8b5b0001ff9bfd8bffddfda1df8b80f1c47f47fad6c1c8d6c8d6c8d6c8d6c8d8b710001ff80fad80f141f115c80f157f57f031c31380f1011c0e180f18b5c1c5c1710001ff5b0001ff9b37e0001ff13c6df0ead80f0e1adad1ad180f1ad541df8d61a0001fff0f0b0b11b0b6095fcb0001ff009b0109b1b0b68b0b1c40001ff0b607e0001ff011b80f6ad0bad0e163bf010105f441df8d111ff0f11f090001ff7cf1b60001ffdb00b14d0100ab0001ff0ccddf740001ff007c0001ff630001ff0d0001ff18bb20001ff2e0001ff1610001ff2cfbb1df0842df1c0001ff01b70df80f1ad210001ffad16d1df0e10101b70df341df8d1f0f29f1ccfdb20b10212eaf125f101090001ff116c0001ffa3f8b4bf320001ff8b8b2cfab1dfa3f8bb42dfec0001ff11b90df80f1ad1e120e18b810001ffad80f1c60001fff0f80f80f141f41f8d380f103138d180f1011e0001ff118d41f80f18b80f1710001ff2cf290001ff3960001ff180f1ad6d6dfadad11ad0e147fad41fc7f8d950001ff8d8df0f3b1bcd8a0001fff0f0bf0f03b8df0f3bf60001ffcd290001fff0f03b8d3beafcd960001fff0f8b3b0f0001ff1b740001ffab0001ffc61df5cf0f3b41f41f5c152dff0f80f5cad3b41f5c41f5c41f5c550001ff0bc00001ff9b1b8d6f0f0b0b6dd0b0b6dd00b6cbf09b0db09b8bdb8bc6f08b0f2f09bede90001ffed80f6ad0baded0b6ed097f0dd0001ff8b231df80fad141f80f6f0f80f80f61c0001ff1cbadf606c92df08d0108d41f1f40001ff80f666f66f8b80f0b60050001ff01ad11b92df0ad01ee8df01ad41f2f0f3bb5adf8d0e057f02e0001ff5e04d0e0baf8d3b2f30001ff54f007f0001ff2e033b32057f080f2e035ce00001ff2cd057f095fba0001ff008d5e04d0e0dcbcf2cd25f007b1df2e03bc32c92df0080f2e03bcdbf8ff00001ff28feaf33f054f08de80001fff0fe40001ff9a0001ff97fdbf60001fff2f0bf2ff2f4d0ea1dfd7f0842df54f0ffddfda1df8bb42df54f8bf2ff2f00d0f08b033f5ddd5ddb080f2c0001ffad840001ffad5de3edfa91df0942df7d0001ff8be10001ff80fad141f8d01080f1f0f80f80f17a0001ff1ad14d08d41f0108d41f1bcfdbdb080f18b80fe3edfb40001ff01ad0e100ed5df0ad01ad41f1f0f3b1e0df5df8d0e0d7f07cfed0001ff7cf0e08d3b1950001ffeaf00d7f00ffddfffddf2a1df0e013b110041f0080f0e015c 123))) (by decide +kernel)
def ZfP : List Zm := Zr Zh 256 11 [0xbc0c0814180412,0x980c0814180412,0xc0820180412,0xc08169c0412,0xc082014440412,0xc0814440412,0xc7c0814c00412,0xc0814c00412,0xc0816400412,0xc099414601c0412,0xc08f814601c0412,0xc083814601c0412,0xc082014601c0412,0xc4c0814601c0412,0xc280814601c0412]
set_option maxHeartbeats 0 in
lemma ZmH : Zg Zj ZfP := capStep Zat (Zq 269 326 0 (Zb Zl 718 (unW 0x22837f2b8f81e2802b3f828bd1e2128019d7df81221221165fa3f8c4bf28c22a3f2f12df2a3fa3fa2aa7df2142382463fdf844244224142c51df338460001ff37f33856f20e3803c96df8382d1e31380184cadf1331331170f56f388c363fdf8233e12df1e313436d6df234434b42c341447f3050001ff0b910001ff2770f637f0b261d700b3f0b0012fbe0610001ff0e00c0e09b8c27abddf0e0c12df0a0e03bc373635f0b35f0b002b0ab0e038cdb260001ffa41df21d70fdc37f4c221d1d0095fec3e0590001ff00fe0dcbe8df8c21d1d7e0340f323335f40f00e02df2e0340f331df33473637f336240c92df0c96df4002dbe0c92df0c92df2e070f56f473666f66f8c30c92df0f02df2e04344b92df0e04b02c00ee8df043950001ff3b51df3423437f334240095f43e070f00fe070f56f42348c30055f2e03434245e0ee8df0447f39d20f9d20f00b020f019f004d020f9d102df5b0001ff0b019f020f386df2d9d2d9d09d09d2d941df5b54f0b05b0db05b0fbf04d03f0001ff55f5bd71df84f0b023f05b301df0e5b05b05b301df5b5b811f8f0001ff5b5b85bd3f6095f5b009b080fbf00b09b1b5b8a90001ff5b85b0b603d045b5b82a0001ff5b5b48463bf04045b841df94fb6f0b00b031f023f004d031f8b23f8b0b0f2f031f71f94f71f0b08d0001ff08f0001ff8b350001ff0b741df9b1b0b6db0b0b654f0b600b609b0db00f2f0bf2f09b8bdb8bc6f08b0f2f09b71fde1df71f0b6561df0b71f71f608d0001ff0590001ff8b4b5b41f8d05b08d05b004d08d41f5b3e0001ff0b013f07e4bdb250001ff641df94fdd0bdd0beafbc0001ff830001ffac0001ff430001ff31f8b23f8bf2f8b31fedaf0001ffed0b840001ffed97fed250001ff8b8dc7f8d3c0001ff8d8d157f57f021c2128d1d7fd7f010b11ef1c17cf118d18b8d1c8d1710001ff3b0001ff9b2acf180f118f18fad116c1d6f1120e16c8d8d6f60001ff8d1c8db5adf8d000b601c026f08d68b8d1c8d0d0001ffa40001ff0b600b1df080f6ad6c1c8d6c8d6ccbadf608d08d6c 95))) (by decide +kernel)
def ZfQ : List Zm := Zr Zh 256 11 [0xc7c0814601c0412,0xa80c0814601c0412,0x6c0c0814601c0412,0x1d40c0814601c0412,0xbc0c0814601c0412,0x980c0814601c0412,0xc7c14601c0412,0xc7c08601c0412,0xc0816981c0412,0xc280814781c0412,0xc0814781c0412,0xc082014c81c0412,0xc280814c81c0412,0xc7c0814c81c0412,0xbc0814c81c0412]
set_option maxHeartbeats 0 in
lemma ZmI : Zg Zj ZfQ := capStep Zat (Zq 269 326 0 (Zb Zl 849 (unW 0x4b21ef6a02df9d789df09f5df5e09f5df0b5adf0b5adf0e0baf69d2f71df9f5df0789df2e06ac32c9adf09f5df3e03ac2263c7b2e2789df0b0095f0e08ae0fbf4e0baf1b1b2648f0e20b009b2e03236ac27b23203bf042e031e23c7b2e29f5dfbd1e257f57f00e25b822020284e2029d7df4e212bafbda3f4c4bf248f22a3f2b22df2a3fa3fa2aa7df1e2327b2e244e2c11df0bac3c3c7bbaf3cbaf67b7b264c0b9f5df3c000b009bbe08e0001ff0e00c0e0baf3c7b248fc6f0e09b0a0e07b7b37b36acac7b7bac002b0ab0e037bc41df254f057f05b0020f0e0a4e0f53df0e04d0e0dc8c28c31f0064f0a05cf003bc32c92df004b02c0e038c22811f282257f25b820e82bd0e2a80e2128019d7df81f53df221221111fa3f8c4bf28c2960001ff2a3f2f12df2a3fa3fa2aa7df2142382484c92df4244224142d51df4b256f005b0020f0e02c7e04d0e070f56f24c00560001ff0a0e01e4b35f3e4b2c1e4b47f4b85b5b8cddf895f1dd3fec065f085b0f57df895f0fbf0065f4c85bb3f895f1dc90001ffec03d045b85b4c96df895f443bf04045b8a21ef60b0b8cddf095f5e0f57df095f095f0e09b1b60bb3f095f2e03bc60b2c96df095f2e03bc2c7f70f0e2800e28cddf828fb23c228d7fd7f01218d6f12212211288c2a0f70fb8f80e2dd1e213818f18f24428d6f44244fb2414270f261d7279f5df0e08cddf0b00fb02fe070f68c70fa0f70f2700db2e03635f70f370f70f370070f2e0370f70f221d1d21d1d4e095fec5e0d7fd7f000b11ef8e070fa0f8c70fa0f0b11ef70f21d00db2e03335f70f370f70f320070f2e0370f70f2a0fec70f1d70fa0f70f70fa0f57f57f070fa0fbaf70f95f65f9b9b20ffb70fa0f070f070ffba0f3c70f70fa0f070fa0f70fdc4c9bdcdc9cdcdc4cff5df70f8c8c65ffd8c9bfd8c222dfdcfdfda8c97bdfdc8c3a0f47f47f35f70fa0f5e70ffb1e70f8c011df0e3424423400e395f4344b4b3407b03fb37b3340131413313311348c3a0f70f4233e90001ff1e313c6df35f0e30e4334b34b42c34313432280d0001ff37f0e281b70b0e09bee0310001ff4e09b1b288c228ec70b0e0022df2e0423835f224382440e042e042 100))) (by decide +kernel)
def ZfR : List Zm := Zr Zh 256 11 [0xc0816ac1c0412,0xc0816b01c0412,0xc0aa0141c0412,0xc08203c141c0412,0xc083c141c0412,0xc0838141c0412,0xc0868141c0412,0xc0820a4141c0412,0xc09b4141c0412,0xc096c141c0412,0xc088020141c0412,0xc4c0820141c0412,0xc280820141c0412,0xa80c0820141c0412,0x6c0c0820141c0412]
set_option maxHeartbeats 0 in
lemma ZmJ : Zg Zj ZfR := capStep Zat (Zq 269 326 0 (Zb Zl 1042 (unW 0x721df9b2d12ffb4a0001ff12ffb3c20ffb6fb02f12f9b12ffbfb02f3c9b3c9b1b65f9b6fb790001ff12f012ffbbaf3c9b1b9b0cfb09cfb3c1e9ca7f9b0e9c2e1df9b9c9cff5df1eaffddfaabddf0eaffddfaa2bfb47f47fabfbfb2dfb2dfb1e2dfbfb2dfb9cfbaab60001ff2b621df9bab2b2bac2bfb7b4b4b2b2bac2bac2bfbfb7b7b444c9b2b2b02bfb7b4430c2b02bfb7b4313f1ba7f9b1331e1df9b3af32b2ba2bfb7b4080dfc6f3080df33af33c6df0eab2babab4bab2cab2c4eab2babab42ff40001ff151df12f83c42f842fbdcc0b0df28f5b86864f31fdb33f88dbecdb28fcc268db690001ff028829c20c8029d7df829c9c42ff80001ff1222cf3d0001ff9c2abe8df2eac6f0ea9caa4faf2b8ab480e4a90df4c0001fffaffaf4242aa42f140001ffe51dfab2b2b990001ff3c2b2b8acac2d2dacac4b4b2b2bdb2b42f2b88ec2a0001ff2d32b2b02b8832d30c2b02b8313f27f42ff80001ff1332cf9b1df27f32dac2b2ba2b806fc6f306f327f32babab6d6df0eab4bab2cab2c3eab47fab121df1bacc7f3cfb0001ff3c3c73c7b3c7b5b7ec1d1b70b3c673c7b3c7b73c7b1b770b3c6707b3c3c7b0d70c3c07b1b7a7f1b1d0df1b7f20001ff1b1d0df1b3c7b25f7160001ff3ca7bc6f1bf5f1b0df5f7b3c7bacac7bae0001ff3c2b7bab7bac7acac7b7b77bac7bac7bb1f12f3c20f63c3c5b6ec0b63c3c0b60b9c3c9c9c4d697f0b09c6c40001ff0b9c9caeaac3cb1fac4b62cac69fddfac9c9caab1f12f3ca12f3c3c5b9bec8d0001ff12f09b0a9b0012f0af0df04d9b0e0d00001ff012f3c3cb22dfffddf48f9b00ffddfaf0df0ac3cb1fac4bb1f47f47f2cacb1f0b1f0b1face11df0bac3c3c7b0b3c660b64c0b9b3c3c7b667b0b60ba607b3c7b7af7af0b6190001ff0b7af0b0c3c07b6130001ff0b7af0b9b3c7ba22df48f9b3ca7bc6f0b48f0b7af48f7b7bac7bac6acac7b7b2b7bab7b67bac7bac7ba50001ff0b051df9b1b20f63c0b5b6ec0b0b62cf0b0b6ec0b1e9c4d697f0b09c9c6130001ff0b9c9cbea9b1b922dfec4b62c0b2c0b0b669f0b9c9caadbf50001fff41dfdbec20f97f3cb6fa25fecec260001ff02a0001ff42f0a5e0001ff0064f064f04d64f0e0510001ff031fbe8df8c31fec8c25f0064f64f031f40fdb40f4be80001ff2c40faf0001ff064f07c0001ff40f810001ffecec1d20fec3c1d0b4c95fec0b0b1daeca0b01d16f4cecd6f1d4dec01d0b020001ffa8f65f8c612dfec1d64feca1d0b8c16f8c4c10fecd6f10f4bec2c10f0b10f16f10f7f0001ff10f050001ff0bd41df9b1b70b64c0e0b6612f9b3c760e0b667a0ba6079b1b16fd6f70b6290001ff0ba8f0b0c16f076440001ff0ba8f0b9b8cdbb7f728f23fa7c6f0b8c8c16f8c9b10f312dfd6f70b6661df0b10f10f2bff0001ffab7610f16f10fe50001ff10f4bd6f41d20f43c1d70f25b422c40270f19d7df414d4012820001ff170f56f4d6f1d5b4a1d0b213f14e4b2c4b4b35f4b4bee8df0e4b9d2060001ff9d20f005b0020f0e05b5e057f057f04d0d7fd7f0020f9d24c057f01a0001ff0a0e032d32c92df004b02c0e032d9d29d20f0e057f0a0e05b4e0f53df0e04d0e020f9d248fc02df0002f0a05cf0032d32057f04b02c0e032d 147))) (by decide +kernel)
def ZfS : List Zm := Zr Zh 256 11 [0x980c0820141c0412,0xc280880141c0412,0xc7c0880141c0412,0x980880141c0412,0xc0908141c0412,0xc099c141c0412,0x7408141c0412,0xde008141c0412,0xc28f008141c0412,0xc7008141c0412,0xea408141c0412,0x6c0c2808141c0412,0xbc0c2808141c0412,0xac08141c0412,0x7cac08141c0412]
set_option maxHeartbeats 0 in
lemma ZmK : Zg Zj ZfS := capStep Zat (Zq 269 326 0 (Zb Zl 930 (unW 0x5b85bd3f6295f5b0b25b86f0001ff5b501df19b181fbf60b15b8200001ff5b9b1b85b0b623d15b8b1f5bac445b8463bf24145bb1f5b3cd3f02f3c5bfa0001ff02f3c5b501df0b3d0001ff501df02f3c5b190001ff0b071dffd0df501dfac3c5bac5bac5bac5bacbd20f682dbbdbb0001ffbdfb23cbd82ecbd2bd9f5dfbd226202d3f229ccc7b0001ffbd12bd2cd0df2029d7df0e2110001ff2bdcca3fa3faaafbda3faaf4bf65faafaafcca3f2aa7dfee0df242fafbd20ebd2fb5e2aafbd20ffb8bd02f02fdbbdfbbd02f3c31fbd8bdea0001ffbdec2ebd2bdbdbafbd9b3ddcfb0001ff3d65f9c9c14e9c9d7df0e9cdb9c307df5ea30fdfa7001efaa4bd47f47ffaf3ebdfb2ebd9c9caa5b20f83c3c83c3c02f3c5b8028b8f29c14d8019ffdf812e00001ff1aea43c4b82c48b8f44241aab1fa02f3c3c02f3ca23f9dec02fbaf3c0b7b0001ff0a40001ff4f0001ffec02f3c4d0d0df0901df0d0dfec0d0dfd00001ff901df02f3c3c84fececda0001ff30fdff5f7001ef0d0dff5fac02f3c4bb1f2cacb1facb1facb1facb1fac0e5b1e85ba85b5bbd225b8640001ff2bf0001ff0b0df2282bd115b81f0df19c85f119d7df812d00001ff111fbda3f4c94f0b0dfa3fa3fa4c4bf5bf5f5b25fa3f2aa7df3d140e5b87b45b5b445b5b84424145b5b20f83c5b882f5b3f0001ff05b8008009c04d8009c80f53df05e0001ff09ea5cfaa45b4b82c4882f44040aaf51df4b5b3c02f3c5b0c0001ff02f3c5be70df13f2c0001ffe70df02f3c5b081df132dff61df13fe70df1e4b18f3e4b47f4b9d20f20f1d20f20f3c1d20f9c0001ff9dd3fd3f0b0b1dd3fd3f02f0b01d20f9d9d7dfec1d4dec01d0b300001ff19f20f9decec1de32dfeca1d0bf20001ff19f19f20f9d2d9d9d1d4b9d2c1d9d2d9d2d9d2d9d20f20f1da20f3c1d20fbaf9decec1dd3fd3f0bec01d20f9decec1d4dec01d8b0dfa00001ff19f20f9d33fec1d02feca1d3a0001fff5f8b0dff5f20f9d2d9d9d1d4b9d2c1d9d2d9d2d9d2d9a21ef8fc0001ff2df8df8c7f2d3f02f3c8d7fd7f19f19f7df8c7f102f12f00001ff185bc7f8f79df1d02f3c5b0001ff23d1818f18fac472f8c7f45b43c42414ac5b20f83c7b5b5bdf8df5b88d3f72295f1d1b7d3fd3f67071b115b8040001ff5b401df1882f7d9f1b07fbf71b11b1b5b8f5f5b82f875b0001ff1b1b71b720d140e5b8ac5b7b45b845b5b445b743bf24145b5b20f87b5bc7f5b88bd225b8640001ff282f82d3fd3ff32dfec22bd115b80f0df19d7df819cec112300001ff1bda3f4c4bf1dec1d28feca3fa3fa1de22dfa3f2aa7df3d140e5b87b45b845b5b445b1d424145b821df9b2dc7f3c31f3c20f8685b0001ff12f9b12ffbfb3c3c88ec9b6802fb3c8820c8d7fd7f02fb3c829b1ba7f9b1224e1df9b8c0df212f8a12ffb3c8e80dfc6f2e80df23d22b818f18fab0efb8d6ffb442d2dfbfb4fb4fb4fb 132))) (by decide +kernel)
def ZfT : List Zm := Zr Zh 256 11 [0xc7cac08141c0412,0xcec08141c0412,0xea808141c0412,0x6c0c7c08141c0412,0xfa008141c0412,0xc08681c0412,0xc7c08201c0412,0xc08141e4406,0xd0c08141c06]
set_option maxHeartbeats 0 in
lemma ZmL : Zg Zj ZfT := capStep Zat (Zq 269 326 0 (Zb Zl 502 (unW 0x1e4b5b3c4b4b9d3c4b4b5bec9d3c4b4b5bec13f11f701df9d3c4b4b5bec42f23f13f701df4b20f3c20f3c5bdb9c3c0e9cf42df9c5e4b5ea4b4b0b351df80b0b81bd3f60b8a0ba6895fec0b0bd9f1b8ff1df0b3c0df0b83dfbf60b0b9b1b8abddf0ba0b83dd9f3d41b80b48463bf0b3bf0b43d43d950001ff251df31fec0bcd0001ff0bec2e9c220001ff9c5eadb69f442dfec0b361df69f9c9caa5b20f802f3c5b5b85b62829b14d8f30001ff5b018160b19b1b85b6a3f20a0df145b4b82c5b2c484624145b6f0df20ffb81b4c0001ff0e9bfb1b02f3c9b1b89bec9b9b1bd3fd3f61b09bd3f1bbaf1b95f65f9b9bd9f9b09b9b1b9c1b8a0001ff9bdc9b3ddcfbf1b9b9bff5df1b3d1b9b1bfdfda9b3dfd65f9b1bfd9b97bdf3ddc49b47f47f05f9b9b4f0df1b9b1b2d9bfb9b3ddc1b3bf9bdcdc3ddc5b20f802f3c5b3c8df8df3c5b3cd3f02f05b80080002f04d8d7fd7f007cf800d50001ff002f3c5b8a5b87cf5b9b03d043c4b818f18f2c48df01ef440404acb1f20f602f3c02f3c02f3c5b69d0bd3f6789df3c02f3cd3f6ec0b02f3c4d6a7f0b00b3f0dfecd3f6620001ff0bbf0df0b02f3c0b6a0b3c0001ffec0b6d3f0b3f0dfbf0dfac02f3c4b62cacb1fac8c11ef6d3facb1facb1fac0e5b1e85b5b885b5bd3fd3f6622d3fd3f660295f5b0b29b1b115b86f0001ff5b501df1d9f1b0181fbf60b19b0e1b5b89f0001ff5b9b0e1b85b0b623d1440e5b8ac5b7b0e45b5b8463bf24145b 68))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZpI : List Zm := (((ZfL ++ ZfM) ++ (ZfN ++ ZfO)) ++ ((ZfP ++ ZfQ) ++ (ZfR ++ (ZfS ++ ZfT))))
set_option maxRecDepth 16384 in
lemma ZjS : Zg Zj ZpI := (Zc (Zc (Zc ZmD ZmE) (Zc ZmF ZmG)) (Zc (Zc ZmH ZmI) (Zc ZmJ (Zc ZmK ZmL))))
def ZfU : List Zm := Zr Zh 256 12 [0xc08141c04102d,0xc08141c04a012,0xc08141c045c12,0xc08141c051412,0xc08141c640412,0xc0814180412,0xc0814601c0412,0xc0814c81c0412,0xc08f8141c0412,0xc0820141c0412,0xc0880141c0412,0xc4c08141c0412,0xc2808141c0412,0xc7c08141c0412,0xa80c08141c0412]
set_option maxHeartbeats 0 in
lemma ZmM : Zg Zj ZfU := capStep ZjS (Zq 269 129 0 (Zb Zl 726 (unW 0x430001ff4b2c4b4bb1f4b20fac4b4bb1f4b20fac5ba7f4b4bb1f4b20fac5bf70df13fa90001fff70df4b4ba4b20fac5b830001ff1d0001ff28f13ff70dfef5df0e2c4b5e2c4b2c2c510001ff9d5b11f02f11f55f5ba7f2c01ef0b84f695dfdb84f26f3c0df201df4d5bdb8af201df201df5b201dfc6f0bd30001ff201df5d0001ffa20001ff9d0001ff5ba33f5b020001ff9e0001ff0b84f3c0df201df5b001df4b5b2c33f2c1e5b6a5df001df5b001df5b001df910001ff9d5b02f94f5bf8fe90001ffb50001ff7a0001ff5bdb8af5b9cf9cae0df4d9cae0dfae0df417df9cae0df9c240001ffae0df2d0001ff1e5dfa095dfc30001ffaa9d0001ff1e5dfa5e6df9ca5ba90df4b5b2c1e5ba90df9ca90df5bae10001ff2c4b4bc90001ff02f4b4b5bb1fb1f9db1f4b4b8af4b5b9cf9db1f4b4b060df4b5b060df13f890001ff060df9db1f4b4ba4b5b830001ff1d0001ff820001ff13f060df4b2c2c116df5e2cba8df2cb1f036df9ddb9d9d02f3cccfec2c01ef2c01ef5c0001ff02f02f3c9d02f3cb80dfec4d02f02f3cb80dfa40001ff801df9d3cb7fece80001ff02fa3c1d0001ff310001ffb80df801dfac02f3cb1fb1facef0001ff02f4bac2c3cb1facb1facb1facdbb7f020001ff33f31f9d0b02f560001ffe90001ff0bdb94f0b850001ff6b0001ff0b94f0cf2f0cf2f4d0cdbddf2ff2f0c28fb40001fff2ff2fddadc0001ffa626df230001ffaa0caddab7d0001ffab4b0b2c360001ff2cab0bab0cab8a0001ffa720001ff4b2c5bb1f4b4b02f0e4b690001ff4b9db1f5b94f9db1f5bebf4b4b55f4bebf4bebf690001ffebf9db1f5b8af4b4b091df091dfa4b0b930001ffebfebf1e2c6d1df1e2c928df0e2cb1f9d02f3c435df9ddb9de50001ff09c0001ff02f02f09d00e0df00a50001ff04d002f016edf9d3ccb0001ff540001ffbbf0ad0001ff02fa00e0df0ac3cb1facb1f04bac2c0b1f0b1fac830001ffdbecc5f0695dfdb84fc5f9de90001ff02f064f064f00360001ff04d0ff0df08a0001ffb50001ffddec960001ff0890001ff25fa064f031f35f31f35fdb04bdbf2c064f03a0001ff35fa40001ff29fb7f28f7bf26ff8fe80001ffeaf28fccf690001ffe60001ffc90001ffc50001ff28f2a0001ff260001fff90001ff750001ff42fad31fad42fad33fad2cfadb7f4b260001ff2c5bb1f9db1f5bdb2e4ddb4d4b4b02f0e4bdb0e4b54f0e4b4d4b9da5ba33fa5d2df4d4d4b0e2cd15df2e2c0d1df0e2cb1f9d3c9d3cdbdb9c3c0e9c130001ff9ca35df9daa1e5df3ea090001ff0ea460001ff0ea4d0eaac3cb1facb1fac9c9caa9f0001ffa4ba2ca560001ffdbec33fc5f42fec0e9ceb9df9c9cb7f9c0b9dfaa095df520001ff3ea9d0ead90001ff1c0001ff1ea4d4d1eadd250dfdb250df790001ff250df9c9caa4ba2cad60001ff33f54fdd042f09c09c0a92df0b7f00b9dfaa1e5dfaa626df920001ffaa492dfaa9d0eaad0001ff0ea4d0eaddb30dfddb30df94f09c0a091dfa4ba2ca9db1f9db1f31fdb4db1f4d480df4dc5f480df9db1f42fc5f42fb7f4d480df0e2cdb5e2c97fae2c 141))) (by decide +kernel)
def ZfV : List Zm := Zr Zh 256 12 [0x6c0c08141c0412,0xbc0c08141c0412,0x980c08141c0412]
set_option maxHeartbeats 0 in
lemma ZmN : Zg Zj ZfV := capStep ZjS (Zq 269 129 0 (Zb Zl 166 (unW 0x9d036df9d190001ff9d9d20f28f9d20f9d5ba7f4d20f815df815df19f9d20f9d5b19f8c0dfc90001ff19f9d20fa9d20f9d5b830001ff1d0001ffa20001ff8c0df19f4b20fd15dfd15df2c2d20f2d5beb9df2d5b2d5b2d5b2d9d9d20f590001ff9d20f9d435df9d8af9d2c01ef0b28f4d20f26f9d19f9d20f9d1e0df19f0b740001ff19f9d20fa9d20f9d5d0001ff29f0ba20001ff1e0df19f4b20f2c2d20f9d2d9d2d9d2d9d2d9d2d9d9d20fa7f9d20f9d9d20ff50001ff9d20f16edf9dea0001ffa7f4d9c19f9d9c9d9c19f9c640001ff19fa35df9daa97f0b9dfa8e0001ff0b9dfa4badf9ca4b20fba8dfba8df2c2d20f9d2d9d2d9d2d9c2d9da 32))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZpJ : List Zm := (ZfU ++ ZfV)
set_option maxRecDepth 16384 in
lemma ZpK : Zg Zj ZpJ := (Zc ZmM ZmN)
def ZpL : List Zm := [([0, 1, 2, 3, 4, 5].map xN, 11, 2)]
set_option maxHeartbeats 0 in
lemma ZpM : Zg Zj ZpL := capStep ZpK (Zq 269 18 0 (Zb Zl 32 (unW 0xf60001ff94fb6f29fb6f94fdb4d480df4d480df4deaf480df97fcbf8af7bf26f370001ff4d480df31f2c31f2c42f2c4d2c42f2c 7))) (by decide +kernel)
lemma ZpN : Zg Zj [([0, 1, 2, 3, 4, 5].map xN, 11, 2)] := ZpM

def T_raw : Nat := 18216181103871868979
def wit : Circuit := ⟨[⟨.or, [0,4]⟩, ⟨.and, [5,4]⟩, ⟨.not, [0]⟩, ⟨.or, [5,8]⟩, ⟨.or, [7,1]⟩, ⟨.and, [3,2]⟩, ⟨.or, [6,1]⟩, ⟨.and, [9,12]⟩, ⟨.and, [4,1]⟩, ⟨.or, [11,14]⟩, ⟨.or, [10,3]⟩, ⟨.and, [13,15]⟩, ⟨.not, [16]⟩, ⟨.or, [17,18]⟩], 19⟩
lemma wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
lemma wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := ZjW wit_legal (by decide +kernel)
lemma upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
lemma lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact Zep (T := T_raw) (Tp := stop_T) (V := 14) (Lf := 11) (p0 := 0) (p1 := 2) (p2 := 14) (p3 := 15) (by decide +kernel) (by decide +kernel) stop_B (by change ZJ true stop_R stop_T 11; exact stop_L) (by decide) ZpN h hlt

end PEqualNP.Outside.V_meta_127910__k14_aux

theorem PEqualNP.Outside.V_meta_127910__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216181103871868979 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216181103871868979 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127910__k14_aux.upper, PEqualNP.Outside.V_meta_127910__k14_aux.lower⟩
