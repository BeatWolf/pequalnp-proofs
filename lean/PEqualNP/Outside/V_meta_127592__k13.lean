import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127592__k13_aux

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
def ZbY (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
lemma ZY {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
lemma ZiE {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (ZbY d) b a := by
  rcases ZY h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, ZbY, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
lemma ZmK {u d} (h : allowed u d) : allowed u (ZbY d) ∧ ZbY (ZbY d) = d := by
  rcases ZY h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def ZU (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ ZU u target k (insert (bin d a b) U)
lemma ZU.stop {u} {target : Sig} (hp : proper target) : ZU u target 0 {target} := ⟨rfl, hp⟩
lemma ZU.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : ZU u target k (insert (bin d a b) U)) :
    ZU u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
lemma ZU.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), ZU u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (ZU.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : ZU u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (ZU.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : ZU u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma Zde {u target k S} (h : ZU u target k S) : ∀ a ∈ S, proper a := by
  induction h using ZU.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma ZmL {u target k S} (h : ZU u target k S) : S.card ≤ k + 1 := by
  induction h using ZU.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma Zar (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma ZaD (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma Zal (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma Zat (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
lemma Zap {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
lemma ZbJ (a : Sig) : nrm false a = a := rfl
lemma ZpX (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, Zal, Bool.not_true]
lemma ZmM {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
lemma ZiF (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
lemma ZjF (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, Zal, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, ZiF]
lemma Zcc {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
lemma ZjV {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact Zcc h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
lemma ZaS (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
lemma ZmN (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply Zap
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, ZaS, ha, hb, Zat, Zal, Bool.and_true, Bool.and_false,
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
def ZaJ (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma ZiG (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Zap <;> intro i <;>
    simp only [Zat, Zar, ZaD, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma ZnR : neg zero = one ∧ neg one = zero := by decide
private lemma Zcx {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma ZjG {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := ZiG a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := ZiG b
  by_cases he : a = b
  · subst b
    left
    rcases ZY hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases Zcx ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases ZY hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases ZY hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases Zcx hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases ZY hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases ZY hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
lemma Zdf (a : Sig) : nrm true a ≠ one := by
  intro h
  have := ZpX a
  rw [h, ZaD] at this
  exact Bool.noConfusion this
lemma Zhb {u w a b} (d : Bool) (ha : ZaJ u w a) (hb : ZaJ u w b) :
    ZaJ u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := ZjG (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold ZaJ
    simp only [ZbJ] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := ZmN d a b
    unfold ZaJ
    rw [eq]
    exact ZjG e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨Zdf a, Zdf b⟩)
lemma ZaV {u w} {v : Sig} (h : v = zero ∨ v = one) : ZaJ u w v := by
  refine Or.inr fun hp => ?_
  have := ZjV hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma ZcO {u} (w : List Sig) (i : Nat) : ZaJ u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact ZaV (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
lemma ZnS {w a} (h : ZaJ true w a) : ZaJ true w (neg a) := by
  unfold ZaJ
  rwa [ZjF]
def ZL (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma ZnT (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ZL g = false) :
    ZaJ u (w.map (nrm u)) (gv w g) ∨ (ZL g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : ZaJ u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply Zap
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, ZaS, ZaD, Bool.and_true]; simp only [ite_true, ZaS, Zar, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (ZaV (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (ZcO w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact Zhb d (ZcO w i) (ZcO w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact ZaV (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, ZnR]))
    | cons i l => exact ZnS (ZcO w i)
private lemma ZmO {u target} {w : List Sig} {z : Sig} {k S c} (h : ZU u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ ZU u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := Zde h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : ZU u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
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
        exact ⟨_, _, Nat.le_refl _, ZU.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma ZmP (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (Zar _).symm
  | some a => rfl
private lemma ZpY (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, ZmP]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact ZaD _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [ZaS]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact Zar _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [ZaS]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [Zal, Zar]
    | cons a l => exact Zal _ _
private lemma ZiH (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, ZpY i g w (hg g (List.mem_cons_self ..))]
abbrev Zw (R : Type) := R → Bool
def inv {R} (a : Zw R) : Zw R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Zw R) : Zw R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Zw R) : Zw R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Zz {R} (a : Zw R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Zw R) : Nat := by
  classical exact if Zz a then 1 else 0
noncomputable def mass {R} (xs : List (Zw R)) : Nat := (xs.map cost).sum
def Zm {R} (u : Bool) (pool : List (Zw R)) (v : Zw R) : Prop :=
  v ∈ pool ∨ Zz v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Zw R)) := ∀ a ∈ xs, Zm u pool a
def ZE {R} (u : Bool) (roots : List (Zw R)) : Nat → List (Zw R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Zw R)) (a b : Zw R), ZE u roots p bank ∧ Zm u bank a ∧
      Zm u bank b ∧ c = combine op a b :: bank
lemma ZE.start {R u} {roots : List (Zw R)} : ZE u roots 0 roots := rfl
lemma ZE.two {R u} {roots : List (Zw R)} {p bank a b} (op : Bool) (h : ZE u roots p bank)
    (ha : Zm u bank a) (hb : Zm u bank b) : ZE u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
lemma ZE.ind {R u} {roots : List (Zw R)} {motive : ∀ p bank, ZE u roots p bank → Prop}
    (start : motive 0 roots ZE.start)
    (two : ∀ {p bank a b} (op : Bool) (h : ZE u roots p bank) (ha : Zm u bank a)
      (hb : Zm u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (ZE.two op h ha hb))
    {p bank} (h : ZE u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Zw R) : Nat → List (Zw R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Zw R) (rest : List (Zw R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
lemma Run.stop {R u} {goal : Zw R} : Run u goal 0 [goal] := List.Perm.refl _
lemma Run.perm {R u} {goal : Zw R} {s : Nat} {xs zs : List (Zw R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
lemma Run.two {R u} {goal : Zw R} {s : Nat} {a b : Zw R} {rest : List (Zw R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
lemma Run.ind {R u} {goal : Zw R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
lemma Zbn {R} (a : Zw R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
lemma Zhc {R} (a : Zw R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
lemma Zax {R} {a : Zw R} (h : Zz a) : Zz (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
lemma ZaP {R} (a : Zw R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
lemma Zdl {R} (a : Zw R) : cost (inv a) = cost a := by
  have : Zz (inv a) ↔ Zz a := ⟨fun h => ZaP a ▸ Zax h, Zax⟩
  by_cases h : Zz a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Zz (inv a) from fun x => h (this.mp x), ite_false]
lemma ZaT {R u} {bank : List (Zw R)} {a} (hu : u = true) (h : Zm u bank a) : Zm u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (ZaP a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (Zax h))
  · exact Or.inl h
lemma ZhS {R} {a b : Zw R} (op) (h : Zz a) (g : Zz b) : Zz (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
lemma ZhT {R u} (op) {a b : Zw R} {bank}
    (h : Zz a ∨ Zz b) (ha : Zm u bank a) (hb : Zm u bank b) : Zm u bank (combine op a b) := by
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
lemma ZaE {R u} {bank v} (w : Zw R) (h : Zm u bank v) : Zm u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
lemma ZjW {R u} (roots : List (Zw R)) {p bank a b} (op) (hp : ZE u roots p bank)
    (ha : Zm u bank a) (hb : Zm u bank b) :
    ∃ q next, ZE u roots q next ∧ Zm u next (combine op a b) ∧
      (∀ v, Zm u bank v → Zm u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Zz a ∨ Zz b
  · refine ⟨p, bank, hp, ZhT op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Zz a <;> by_cases cb : Zz b
    · simp only [cost, ca, cb, ZhS op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Zz a := fun h => c (Or.inl h)
    have cb : ¬Zz b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, ZE.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => ZaE _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
lemma Zdv {R u} {bank : List (Zw R)} {d a b} (hd : allowed u d) (ha : Zm u bank a) (hb : Zm u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Zm u bank x ∧ Zm u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases ZY hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, ZaT hu hb, rfl, Zdl b⟩
  · exact ⟨false, inv a, b, rfl, ZaT hu ha, hb, Zdl a, rfl⟩
lemma Zdg {R u} (roots : List (Zw R)) {p bank a b} (d) (hd : allowed u d) (hp : ZE u roots p bank)
    (ha : Zm u bank a) (hb : Zm u bank b) :
    ∃ q next, ZE u roots q next ∧ Zm u next (comb d a b) ∧
      (∀ v, Zm u bank v → Zm u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := Zdv hd ha hb
  rw [e, ← cx, ← cy]
  exact ZjW roots op hp hx hy
lemma Zay {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
lemma contraction {R u} {goal : Zw R} (nc : ¬Zz goal) {s ws}
    (h : Run u goal s ws) (roots : List (Zw R)) {p bank}
    (hp : ZE u roots p bank) (hs : supply u bank ws) :
    ∃ q next, ZE u roots q next ∧ Zm u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := Zdg roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases Zay hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Zay hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := Zhc a (kept kb b rest) ka
    have hlen' := Zhc b rest kb
    rw [Zbn] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [Zbn, Zbn]
    omega
def observe (a : Sig) : Zw Row := fun r => bit r a
def table (f : Zw Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
lemma Zaz (f : Zw Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
lemma Zbq (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact Zaz (observe v) ⟨j, hj⟩
lemma ZhU (f : Zw Row) : observe (table f) = f := by funext r; exact Zaz f r
lemma ZjH (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact Zal _ _
lemma ZfR (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, Zat, comb]; split_ifs <;> rfl
lemma Zcd {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
lemma ZaF {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
lemma ZaQ (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma ZaK (a b : Sig) (U : Finset Sig) :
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
lemma ZnU {u} {T : Sig} {k S} (h : ZU u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using ZU.ind generalizing v with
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
      exact ZaK a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, Zcd, Zcd, ZfR] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
lemma ZmQ (f : Zw Row) : table (inv f) = neg (table f) := by
  rw [← Zbq (neg (table f)), ZjH, ZhU]
lemma Zjz (d : Bool) (f g : Zw Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply Zap; intro r; rw [Zaz, ZaS, Zaz, Zaz]; cases d <;> rfl
lemma Zbr {u} {bank : List (Zw Row)} {a} (h : Zm u bank a) :
    ZaJ u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply ZaV
    cases b
    · exact Or.inl (Zap fun i => (Zaz _ i).trans (Zar i).symm)
    · exact Or.inr (Zap fun i => (Zaz _ i).trans (ZaD i).symm)
  · have := ZmQ a
    refine Or.inl ?_
    rw [← ZjF, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
lemma ZfS {u} {roots : List (Zw Row)} {p bank}
    (h : ZE u roots p bank) {T k S} (run : ZU u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ ZU u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using ZE.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, Zjz] at sub
    have rep := Zhb d (Zbr ha) (Zbr hb)
    obtain ⟨k', S', hk, run', sub'⟩ := ZmO (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def Zag (a : Sig) : Bool := !(bit 0 a)
lemma ZpZ {u} {w : List Sig} (h : w.all Zag = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact ZmM (by have hw := List.all_eq_true.mp h a ha; simp only [Zag, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
lemma ZjX {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : Zag T = true) (nR : roots.all Zag = true)
    (h : ZE u (roots.map observe) p bank) (hit : Zm u bank (observe T)) :
    ∃ k S, k ≤ p ∧ ZU u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := Zbr hit
  rw [Zbq] at hm
  unfold ZaJ at hm
  rw [ZmM (by simp only [Zag, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := ZfS h (ZU.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, Zbq, List.map_id']
  rw [e, ZpZ nR] at hs
  exact hs
lemma Zbc {u T k S} (h : ZU u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using ZU.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [Zat, Zat, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
lemma ZiI {u T k S} (h : ZU u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := Zbc h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
lemma Zcy {u T k S} (h : ZU u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using ZU.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [Zat] at hp hn
      subst none
      rcases ZY hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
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
def Zpl (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, ZE u (roots.map observe) p bank → Zm u bank (observe T) → L ≤ p
def ZB (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬ZU u T k S
def ZcA (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
lemma Zdm {u roots T L} (hp : proper T) (nT : Zag T = true) (nR : roots.all Zag = true)
    (essential : ∀ a ∈ roots, ZcA T roots a)
    (noRun : ZB u T L roots.toFinset) : Zpl u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := ZjX hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact ZiI run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
lemma Zbd {v : Sig} (hv : proper v) : ¬Zz (observe v) := by
  rintro ⟨b, h⟩
  have hr : ZaJ false [] v := by
    apply ZaV
    cases b
    · exact Or.inl (Zap fun i => (congrFun h i).trans (Zar i).symm)
    · exact Or.inr (Zap fun i => (congrFun h i).trans (ZaD i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
lemma ZmR (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
lemma ZjY (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def ZcB (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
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
lemma ZC (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
lemma ZR (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
lemma Zan (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
lemma ZaW (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
lemma nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
lemma ZaL (w p : Nat) : ZcB w (Nat.pow 2 p) = w.testBit p := by
  unfold ZcB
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
lemma ZfT (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply Zap; intro r; rw [Zat, ZC, ZC, ZC]
  by_cases h0 : o = 0
  · subst h0; exact ZR a b _
  by_cases h1 : o = 1
  · subst h1; exact Zan a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [ZaW, ZR]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [ZaW, ZR]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
lemma ZnV (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
lemma ZmS : W full = one := by
  apply Zap; intro r; rw [ZC, ZaD]; revert r; decide +kernel
lemma ZcP {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def Zai (R : List Nat) : List Sig := R.map fun i => W (xN i)
def ZP (u : Bool) (R : List Nat) (T L : Nat) : Prop := Zpl u (Zai R) (W T) L
def Zu (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (Zai R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev Zxg (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ Zag (W T) = true ∧ (Zai R).Nodup ∧ (Zai R).all Zag = true ∧
  (∀ a ∈ Zai R, ZcA (W T) (Zai R) a) ∧ proper (W T)
lemma ZbK {T R E} (h : Zu T R E = true) : Zxg T R := by
  simp only [Zu, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ Zai R, ZcA (W T) (Zai R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [ZC, ZC]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [ZC, ZC]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (ZC 0 T).trans h0; simp only [Zag, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (ZC 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [Zag, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, Zar, Zar] at hd; exact hd rfl
      · intro hh; rw [hh, ZaD, ZaD] at hd; exact hd rfl
lemma Zxh {u T R E K} (hB : Zu T R E = true) (h : ZB u (W T) K (Zai R).toFinset) :
    ZP u R T (K + 1) := by
  have b := ZbK hB
  exact Zdm b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
lemma Zbv : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def Zam (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
lemma Zbo {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
lemma ZmT {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (Zam ws a b d ka kb).length ≤ cap →
      ZB u T (cap - 1) (Zam ws a b d ka kb).toFinset) :
    ZB u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using ZU.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := Zde tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, Zbo (hn.erase _) b, Zbo hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [ZaQ, ZaQ, er, he, her]
      exact ZaK a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := ZaF kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (Zam ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, ZaF ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (Zam ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := ZmL tail
    have len : (Zam ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def Zce (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def Zad (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def ZT (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def Zac (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
lemma Zcf (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((Zac rest a b z ka kb).map W).toFinset = (Zad rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [Zac, Zad, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
lemma Zdw (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (Zac rest a b z ka kb).length = (Zad rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [Zac, Zad, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
lemma ZjZ {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ Zac rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [Zac, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
lemma Zhd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (Zad rest a b z ka kb).Nodup) :
    ((Zac rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((Zac rest a b z ka kb).map W).toFinset.card = (Zad rest a b z ka kb).length := by
    rw [Zcf, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, Zdw]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
lemma ZbB : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (ZbB h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
lemma ZiJ {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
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
lemma Zhe {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := ZiJ h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => ZcP (h2 x hx) (h2 y hy) e⟩
def Zp (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, ZB u (W T) k (s.map W).toFinset
lemma Zr (u T k) : Zp u T k [] := fun _ h => by cases h
lemma ZhV {u T k D1 D2} (h1 : Zp u T k D1) (h2 : Zp u T k D2) : Zp u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma Zau {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || ZT z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || ZT z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact ZmS))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
lemma Zs {u R T E K W'} (hB : Zu T R E = true) (hI : Zp u T K W')
    (h : W'.contains (R.map xN) = true) : ZP u R T (K + 1) := by
  apply Zxh hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [Zai, List.map_map, Function.comp_def] using this
def Zl {R S : Type} (rows : S → R) (a : Zw R) : Zw S := fun r => a (rows r)
lemma ZhW {R S : Type} (rows : S → R) (k : Bool) (a : Zw R) (ws) :
    (kept k a ws).map (Zl rows) = kept k (Zl rows a) (ws.map (Zl rows)) := by cases k <;> rfl
lemma Zbs {R S : Type} (rows : S → R) (d) (a b : Zw R) :
    Zl rows (comb d a b) = comb d (Zl rows a) (Zl rows b) := by unfold comb; split_ifs <;> rfl
lemma ZiK {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (Zl rows goal) s (ws.map (Zl rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, ZhW, Zbs] at ih ⊢; exact Run.two op hd ka kb ih
lemma Zdx {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Zz (Zl rows goal)) {roots : List (Zw S)} {p bank L}
    (hp : ZE u roots p bank) (hs : supply u bank (ws.map (Zl rows)))
    (hl : ∀ q bs, ZE u roots q bs → Zm u bs (Zl rows goal) → L ≤ q) :
    L + mass (ws.map (Zl rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (ZiK rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev ZD := Nat × Nat × List Nat × Bool
def Zc (u : Bool) (R : List Nat) (T : Nat) (s : ZD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ Zai R, Zm u (roots.map observe) (Zl f (observe a))) ∧
    ¬Zz (Zl f (observe (W T))) ∧
    ∀ p bank, ZE u (roots.map observe) p bank → Zm u bank (Zl f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def Zdy : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && Zdy xs
lemma ZmU {l : List Nat} (h : Zdy l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [Zdy, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def Zbw : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => Zbw vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
lemma Zcg (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
lemma ZnW (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    Zbw vs w r < 64 := by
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
lemma ZbD (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (Zbw vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [Zbw, ih _ _ hni, Zan, Zcg, decide_eq_false hne, Bool.and_false, Bool.or_false]
lemma ZiL (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (Zbw vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [Zbw, List.getElem_cons_zero]
      rw [ZbD vs _ _ v hv_not, Zan, Zcg, hw v (List.mem_cons_self ..), ZjY, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [Zbw, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [Zan, Zcg, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def ZiM (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  Zdy vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := Zbw vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
lemma Zi {u R T E R' E' G d L vs w flip} (_hB : Zu T R E = true) (hB' : Zu G R' E' = true)
    (hL : ZP u R' G L) (h : ZiM u R T R' G d vs w flip = true) : Zc u R T (d, L, vs, flip) := by
  have b' := ZbK hB'
  simp only [ZiM, ZmR, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := ZmU hnd
  let f : Row → Row := fun r => ⟨Zbw vs w r.val, ZnW vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := ZC _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ Zai R, Zm u ((Zai R').map observe) (Zl f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : Zl f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, ZC, Zbv ⟨vs[j], hi6⟩ (f r), Zbv ⟨j, hj6⟩ r]
        exact ZiL vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : Zl f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, Zbv ⟨i, hi6⟩ (f r)]
        exact ZbD vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, Zai R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : Zl f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, ZC]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact Zbd b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : Zl f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, ZC]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => Zbd b'.2.2.2.2.2 (by rw [← ZaP (observe (W G))]; exact Zax hc)
  · cases flip
    · have obs : Zl f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, ZC]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : Zl f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, ZC]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := ZaT hu ha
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
def ZiN (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => ZiN u (bif Zce u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def ZiO (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Zw Row := Zl f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Zw Row)) (P : List Nat) : Prop := ∀ v ∈ P, Zm u bank (RF f v)
lemma ZbE (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := ZC _ _
lemma ZfU {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [ZC] at h; rw [ZbE, ZbE]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
lemma ZfV {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [ZbE]; exact Nat.zero_testBit _
lemma ZmV {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
lemma Zul {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [ZC] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [ZbE, ZbE]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
lemma Zka {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Zz (RF f v) := by
      rw [← ZfU dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, ZfV]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, ZmV dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
lemma Zxi {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Zm u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← ZfU dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, ZfV]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, ZmV dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, Zul dom] at e
    have e' := ZaT hu e; rwa [ZaP] at e'
lemma ZmW {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : Zce u o = true) (hr : ZE u roots p bank) (hP : PS u f bank P)
    (ha : Zm u bank (RF f a)) (hb : Zm u bank (RF f b)) :
    ∃ next, ZE u roots (p + 1) next ∧ PS u f next P ∧ Zm u next (RF f (nb o a b)) ∧ ∀ v, Zm u bank v → Zm u next v := by
  obtain ⟨e, he, heq⟩ := ZnV u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [ZfT, heq, ZfR, Zbs]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := Zdv (d := e) he ha hb
  refine ⟨_, ZE.two op hr hx hy, fun v hv => ZaE _ (hP v hv), ?_, fun v hv => ZaE _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
lemma ZjI {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Zm u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, ZfV⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
lemma ZmX {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : ZE u roots p bank)
    (hP : PS u f bank P) : ∃ next, ZE u roots (p + cs.length) next ∧ PS u f next (ZiN u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, ZE u roots (p + 1) next ∧ PS u f next (bif Zce u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : Zce u c.1
      · refine ⟨_, ZE.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => ZaE _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := ZmW c.1 _ _ ho hr hP (ZjI hP c.2.1) (ZjI hP c.2.2)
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
def ZbL (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def ZfW (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : Zah) : Bool :=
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
lemma ZbF {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Zm u bank (RF f v) :=
  Zxi dom hP (by simpa only [av, avD] using h)
lemma Zbx {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), ZaG u d P l acc = some s0 →
      (∀ v ∈ l, Zm u bank (RF f v)) ∧ acc + sumc d l = s0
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
        obtain ⟨ih1, ih2⟩ := Zbx dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact ZbF dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := Zbx dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact ZbF dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
lemma ZjJ {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, Zbn]; exact Nat.add_le_add (Zka dom v) ih
lemma Zhf {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Zw Row)) :
    ZbL d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [ZbL, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (Zka dom a) _
lemma ZjK (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((Zad rest a b z ka kb).map observe).map (Zl f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [Zad, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def Zch (u : Bool) (_R : List Nat) (T : Nat) (c : Zah) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Zw Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Zz (Zl f (observe (W T))) ∧ ZE u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, ZE u (roots.map observe) p bank → Zm u bank (Zl f (observe (W T))) → c.2.1 ≤ p
lemma ZmY {u R T c k rest a b o ka kb} (hc : Zch u R T c) (ho : Zce u o = true)
    (nd : (Zad rest a b (nb o a b) ka kb).Nodup)
    (h : ZfW u k rest a b (nb o a b) ka kb c = true) :
    ZB u (W T) k (Zad rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold ZfW at h
  cases hr0 : ZaG u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := Zbx dom hP rest 0 s0 hr0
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
        (sumc c.1 rest + cn c.1 (nb o a b)) + (ZbL c.1 ka a + ZbL c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = ZbL c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = ZbL c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', ZE u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Zm u bank' (RF f (nb o a b)) ∧
        (∀ v, Zm u bank v → Zm u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (ZbL c.1 ka a + ZbL c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := ZmW o a b ho hr hP (ZbF dom hP ha') (ZbF dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, ZbF dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((Zad rest a b (nb o a b) ka kb).map observe).map (Zl f)) := by
      rw [ZjK]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Zm u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact ZbF dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact ZbF dom r2 (hka rfl)
        · exact kb' v hv
    have bound := Zdx f (ZnU run _ nd rfl) nc r1 supp lo
    rw [ZjK, Zbn] at bound
    have m1 := Zhf dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := Zhf dom kb b (rest.map (RF f))
    have m3 := ZjJ dom rest
    have m4 := Zka dom (nb o a b)
    omega
def ZM (u : Bool) (Z : List ZD) (c : Nat × List (Nat × Nat × Nat)) : Zah :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, ZiN u (ZiO s.1 s.2.2.1) c.2)
lemma Zt {u R T} {Z : List ZD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, Zc u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (ZM u Z), Zch u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (ZiO (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [ZfU dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := ZmX q.2 (ZE.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [ZM, Nat.zero_add] using b1, b2, lo⟩
def Zbj (_l : List Nat) (v : Nat) : Nat := v
lemma ZmZ : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (Zbj l a) = W (Zbj l b) → W a = W b := by
  intro l hl a b h
  exact h
def ZhX (_T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && l.isEmpty
lemma Zkb {u T k} (l : List Nat) (hT : ZhX T l = true) (s : List Nat)
    (h : ZB u (W T) k ((s.map (Zbj l)).map W).toFinset) : ZB u (W T) k (s.map W).toFinset := by
  rw [show (s.map (Zbj l)) = s from List.map_id s] at h
  exact h
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Empty
abbrev KwM := Empty
def Zx (q : KwD) : KwM := q
def Zkc (_T : Nat) (_q : KwD) : Bool := false
def Zna (_l : List Nat) (_q : KwM) : Bool := false
lemma ZnX {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : Zkc T q = true) (h : Zna l (Zx q) = true) : ZB false (W T) k (l.map W).toFinset := by
  cases q
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
lemma Zcz (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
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
lemma ZfX (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := Zcz (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
lemma Zbk {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
lemma ZaM (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := ZfX b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
lemma Zdh {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
lemma ZiP {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [ZR, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
lemma Zdi {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← ZiP hv]
  rw [ZaM, Nat.testBit_two_pow_sub_one]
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
def ZV (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (ZV N m) (Nat.pow 2 N))
lemma ZcC (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (ZV N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [ZV, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := ZcC N m x hx
    change x * (1 + ZV N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (ZV N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * ZV N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + ZV N m * x * 2 ^ N < 2 ^ N + ZV N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = ZV N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * ZV N m + 1) * 2 ^ N := by rw [Nat.mul_comm (ZV N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
lemma ZcD (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (ZV N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (ZV N (m + 1)) = 2 ^ N * Nat.mul x (ZV N m) + x := by
      change x * (1 + ZV N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (ZV N m)]
      rw [Nat.mul_comm (ZV N m) x, Nat.mul_comm (x * ZV N m) (2 ^ N)]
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
      exact ZcD N m x hx i' j (by omega) hj
def Zaj (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif ZcB w m then blkM else 0) (Nat.mul (Zaj blkM pow2N w ms) pow2N)
lemma ZiQ (N w : Nat) : ∀ P : List Nat,
    Zaj (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, Zaj, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := ZiQ N w ps
    simp only [List.map_cons, Zaj, List.length_cons, Nat.succ_mul, ZaL]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change Zaj (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
lemma ZiR (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (Zaj (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, Zaj, Zan, ZaL]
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
      exact ZiR N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def ZO (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif ZcB w m then 1 else 0) (Nat.mul (ZO w ms) 2)
lemma ZbX (w : Nat) : ∀ Q : List Nat, ZO w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, ZO, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := ZbX w qs
    simp only [List.map_cons, ZO, List.length_cons, Nat.pow_succ, ZaL]
    change ((bif w.testBit q then 1 else 0) ||| (ZO w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
lemma Zdj (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (ZO w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, ZO, Zan, ZaL]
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
      exact Zdj w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
lemma ZfY {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    ZB uB (W T) k (l.map W).toFinset := by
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
  · obtain ⟨v, hv, hvp, hvq⟩ := Zcy run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [ZC]; exact hpi.2) (by rw [ZC]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [ZC] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := Zbc run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [ZC, ZC, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [ZC, ZC]; exact hw0 x hx
def Zci : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: Zci 15 [x] xs
  | n + 1, acc, x :: xs => Zci n (x :: acc) xs
def Zd (l : List α) : List (List α) := Zci 16 [] l
lemma Znb {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ Zci k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold Zci at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold Zci at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold Zci at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
lemma Znc {l b : List α} {x : α} (hb : b ∈ Zd l) (hx : x ∈ b) : x ∈ l := by
  rcases Znb hb hx with h | h
  · cases h
  · exact h
def Zby (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
lemma ZcE {l : List α} {i : Nat} {x : α} (h : Zby (Zd l) i = some x) : x ∈ l := by
  unfold Zby at h
  cases hb : nth (Zd l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact Znc (ZbB hb) (ZbB h)
abbrev ZJ := List Zah × List KwD × List (List Nat) × List Nat × List Nat
def ZJ.cuts (t : ZJ) : List Zah := t.1
def ZJ.kws (t : ZJ) : List KwD := t.2.1
def ZJ.perms (t : ZJ) : List (List Nat) := t.2.2.1
def ZJ.mts (t : ZJ) : List Nat := t.2.2.2.1
def ZJ.xts (t : ZJ) : List Nat := t.2.2.2.2
def Zdz (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List Zah)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match Zby cuts i with
    | some c => ZfW u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match Zby kwms (Nat.sub i n0) with
      | some q => Zna (Zac rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), Zby nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := Zac rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => ZT w s) else kd.all (fun w => ZT (Zbj l w) s))
    | _, _ => false
def ZS : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match ZS ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def Zbz (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List Zah)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if Zdz u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def Zaa (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List Zah)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match Zbz u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match Zbz u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match Zbz u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  Zbz u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def ZaA (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List Zah)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || ZT z0 s then some hs
      else Zaa true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || ZT z1 s then some hs1
      else Zaa true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || ZT z2 s then some hs2
      else Zaa true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || ZT z3 s then some hs3
    else Zaa true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || ZT z0 s then some hs
      else Zaa false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || ZT z1 s then some hs1
    else Zaa false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def Zdn (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List Zah)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match ZaA u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => Zdn u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def ZfZ (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List Zah)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match Zdn u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => ZfZ u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def Zum (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := Zaj blkM pow2N w PM
  let vw := Nat.mul (ZO w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def Zkd (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List Zah)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(ZT T s)) then none
  else
    let winfo := s.map (Zum u blkM pow2N repM allM PM QM)
    ZfZ u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (ZS winfo) 0 hs
def ZbM (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List Zah)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match Zkd u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => ZbM u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev ZG (u : Bool) (R : List Nat) (T : Nat) (t : ZJ) : Prop :=
  (∀ c ∈ t.cuts, Zch u R T c) ∧ t.kws.all (Zkc T) = true ∧ t.perms.all (ZhX T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def ZdA (T : Nat) (t : ZJ) : Bool :=
  t.kws.all (Zkc T) && t.perms.all (ZhX T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
lemma ZA {u R T t} (hc : ∀ c ∈ t.cuts, Zch u R T c) (h : ZdA T t = true) : ZG u R T t := by
  simp only [ZdA, ZmR, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
lemma Zke {u R T t k next o rest a b ja jb i} (ht : ZG u R T t)
    (hn : ∀ s ∈ next, ZB u (W T) k (s.map W).toFinset)
    (ho4 : Zce u o = true) (nk : (Zad rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ Zac rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : Zdz u k t.cuts.length (t.cuts.length + t.kws.length) next.length (Zd t.cuts) (Zd (t.kws.map Zx)) t.perms (Zd next) rest a b (nb o a b) ja jb i = true) :
    ZB u (W T) k (Zad rest a b (nb o a b) ja jb).toFinset := by
  unfold Zdz at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : Zby (Zd next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ Zac rest a b (nb o a b) ja jb, ZT (Zbj l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (ZbB hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [ZhX, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← Zcf]
          apply Zkb l hsym
          have hsub : (((Zac rest a b (nb o a b) ja jb).map (Zbj l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((Zac rest a b (nb o a b) ja jb).map (Zbj l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (Zbj l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, ZmZ l hlt5 he⟩
            exact hgen _ (Zhd nk)
          have hcard : (s.map W).toFinset.card ≤ (((Zac rest a b (nb o a b) ja jb).map (Zbj l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (ZcE hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : Zby (Zd (t.kws.map Zx)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← Zcf]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (ZcE hg)
          have hqok : Zkc T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (Zac rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [Zdw]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [Zad, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact ZnX (Zhd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : Zby (Zd t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact ZmY (ht.1 q (ZcE hg)) ho4 nk hi
def ZaX (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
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
lemma ZdB (u : Bool) (P Q : List Nat) : ZK u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
lemma ZW {u P Q m1 m2 l1 l2} (h1 : ZK u P Q m1 l1) (h2 : ZK u P Q m2 l2) :
    ZK u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [Zan, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
lemma ZaB {u P Q x} (hx : ZaX u P Q x) : ZK u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
lemma Zqa (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (ZO w (Q.map (Nat.pow 2))) (ZV Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    ZaX u P Q (w, Zaj (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (Zaj (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (Zaj (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := Zaj (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (ZO w (Q.map (Nat.pow 2))) (ZV N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := ZiQ N w P
  have hvw : vw < 2 ^ (M * N) := ZcC N M (ZO w (Q.map (Nat.pow 2))) (ZbX w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact Zdh
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := ZiR N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [ZcD N M (ZO w (Q.map (Nat.pow 2))) (ZbX w Q) i j hi hj, Zdj w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, Zdi hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, ZR, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, ZaW, etu, etv']
    simp only [↓reduceIte]
lemma Zhg (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, ZaX u P Q x) →
    ZK u P Q ((ZS ws).headD 0) (ws.map Prod.fst)
  | [], _ => ZdB u P Q
  | x :: xs, hxs => by
    have ih := Zhg u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := ZaB (hxs x (List.mem_cons_self ..))
    unfold ZS
    cases hs : ZS xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [Zan, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact ZW hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using ZW hx ih
lemma ZdC {u : Bool} {P Q : List Nat} {z kz : Nat}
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
lemma ZdD {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    ZK u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ Zdh
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [ZR, Zdi hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [ZaW, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
lemma Zaw (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (Zad rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [Zad, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
lemma Zcj {u : Bool} {R : List Nat} {T0 : Nat} {t : ZJ} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : ZG u R T0 t) (hn : ∀ sx ∈ next, ZB u (W T0) k (sx.map W).toFinset)
    (ho4 : Zce u o = true) (nk : (Zad (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ Zac (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : ZK u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (Zad (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : Zbz u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zd t.cuts) (Zd (t.kws.map Zx)) t.perms (Zd next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    ZB u (W T0) k (Zad (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold Zbz at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : Zdz u k t.cuts.length (t.cuts.length + t.kws.length) next.length (Zd t.cuts) (Zd (t.kws.map Zx)) t.perms (Zd next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact Zke ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact ZfY ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
lemma ZiS {u : Bool} {R : List Nat} {T0 : Nat} {t : ZJ} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : ZG u R T0 t) (hn : ∀ sx ∈ next, ZB u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : ZK u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : ZK u t.mts t.xts kaM [a]) (hkb : ZK u t.mts t.xts kbM [b])
    (hkz : ZK u t.mts t.xts kz [nb o a b])
    (hchk : Zaa u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zd t.cuts) (Zd (t.kws.map Zx)) t.perms (Zd next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    ZB u (W T0) k (Zad (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : Zce u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [Zce, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (Zad (prefWs ++ bsWs) a b z ja jb).Nodup := by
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
  have sub : ∀ x ∈ Zac (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases ZjZ hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold Zaa at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := Zd t.cuts
  set kwms := Zd (t.kws.map Zx)
  set nx := Zd next
  set m0 := Nat.lor kRest kz
  cases h1 : Zbz u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : Zbz u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : Zbz u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact Zcj ht hn opk nk sub rlen_eq hfit (ZW hkR hkz) (Zaw (prefWs ++ bsWs) a b z false false) hchk
        · exact Zcj ht hn opk nk sub rlen_eq hfit (by have h := ZW (ZW hkR hkz) hkb; rwa [List.append_assoc] at h) (Zaw (prefWs ++ bsWs) a b z false true) h3
        · exact Zcj ht hn opk nk sub rlen_eq hfit (by have h := ZW (ZW hkR hkz) hka; rwa [List.append_assoc] at h) (Zaw (prefWs ++ bsWs) a b z true false) h2
        · exact Zcj ht hn opk nk sub rlen_eq hfit (by have h := ZW (ZW hkR hkz) (ZW hka hkb); rwa [List.append_assoc] at h) (Zaw (prefWs ++ bsWs) a b z true true) h1
lemma ZjA {u : Bool} {R : List Nat} {T : Nat} {t : ZJ} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : ZG u R T t) (hn : ∀ sx ∈ next, ZB u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : ZaX u t.mts t.xts (a, ua, va, kaM)) (hb : ZaX u t.mts t.xts (b, ub, vb, kbM))
    (hkR : ZK u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : ZaA u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zd t.cuts) (Zd (t.kws.map Zx)) t.perms (Zd next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    ZB u (W T) k (Zad (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    ZiS ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (ZaB ha) (ZaB hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold ZaA at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZT (Nat.land a b) s then some hs
        else Zaa false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zd t.cuts) (Zd (t.kws.map Zx)) t.perms (Zd next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := Zau hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZT (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := ZdC (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [ZR, ZR, Zan, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [ZR, ZR]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := Zau hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZT (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := ZdC (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [ZR, Zan, ZR, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [Zan, Zan]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZT (Nat.land a b) s then some hs
        else Zaa true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zd t.cuts) (Zd (t.kws.map Zx)) t.perms (Zd next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZT (Nat.lor a b) s then some hs1
          else Zaa true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (Zd t.cuts) (Zd (t.kws.map Zx)) t.perms (Zd next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || ZT (Nat.xor a (Nat.land a b)) s then some hs2
            else Zaa true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (Zd t.cuts) (Zd (t.kws.map Zx)) t.perms (Zd next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := Zau hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZT (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := ZdD (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [ZR, ZR]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := Zau hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZT (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := ZdD (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [Zan, Zan]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := Zau hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || ZT (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := ZdD (u := true) (z := nb 2 a b) (@Zbk ua ub _ ha.1) (@Zbk va vb _ ha.2.1) (fun i j hi hj => by
              rw [ZaM, ZaM, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [ZaW, ZR, ZaW, ZR]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := Zau hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || ZT (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := ZdD (u := true) (z := nb 3 a b) (@Zbk ub ua _ hb.1) (@Zbk vb va _ hb.2.1) (fun i j hi hj => by
              rw [ZaM, ZaM, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [ZaW, ZR, ZaW, ZR]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
lemma ZjL {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List Zah)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, ZaX u P Q x) → ZK u P Q prefK prefWs →
    Zdn u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (ZS ws) prefK hs = some hs_out →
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
      have hhd : ZaX u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, ZaX u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := Zhg u P Q tl htl
      unfold Zdn at hgo
      cases hst : ZS tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), ZS l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold ZS; cases ZS tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : ZS (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold ZS; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : ZK u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := ZW hkP hsf_cov
        cases hpk_eq : ZaA u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : ZK u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := ZW (ZaB hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : Zdn u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (ZS tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
lemma Zqb {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List Zah)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, ZaX u P Q x) → ZK u P Q prefK prefWs →
    ZfZ u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (ZS ws) prefK hs = some hs_out →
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
      have hhd : ZaX u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, ZaX u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold ZfZ at hgo
      cases hst : ZS tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), ZS l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold ZS; cases ZS tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : ZS (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold ZS; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : Zdn u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : Zdn u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (ZS tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ZjL tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ZjL tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : ZK u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := ZW (ZaB hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : ZfZ u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (ZS tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
lemma Zun {u R T E t k next s hs hs_out} (hB : Zu T R E = true) (ht : ZG u R T t)
    (hn : ∀ sx ∈ next, ZB u (W T) k (sx.map W).toFinset)
    (h : Zkd u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZV t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (Zd t.cuts) (Zd (t.kws.map Zx)) t.perms (Zd next) s hs = some hs_out) :
    ZB u (W T) (k + 1) (s.map W).toFinset := by
  have b := ZbK hB
  unfold Zkd at h
  dsimp only at h
  cases hpre : asc s && !(ZT T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := Zhe ha
    have lt := (ZiJ ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := ZcP (lt x hx) b.1 e; subst this
      have : ZT x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (Zum u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (ZV t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, ZaX u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact Zqa u t.mts t.xts (lt w hw)
    apply ZmT ndW hTm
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
    have hgo' : ZfZ u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (Zd t.cuts) (Zd (t.kws.map Zx)) t.perms (Zd next)
        s [] winfo s (ZS winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := Zqb winfo s [] 0 hs hs_out hfst.symm hwinfo (ZdB u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        ZaX u t.mts t.xts (p1, u1, v1, k1) → ZaX u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        ZK u t.mts t.xts kRest (pW ++ bW) →
        ZaA u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zd t.cuts) (Zd (t.kws.map Zx)) t.perms (Zd next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        ZB u (W T) k (Zad (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact ZjA ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold Zam at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (ZfT d a c) fits
      have e : (Zam (s.map W) (W a) (W c) d ka kb).toFinset = (Zad (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold Zam Zad; rw [ZfT]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold Zam at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := ZmK hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [ZfT]; exact (ZiE hd _ _).symm) fits
      have e : (Zam (s.map W) (W a) (W c) d ka kb).toFinset = (Zad (pW ++ bW) c a (nb (ZbY d) c a) kb ka).toFinset := by
        unfold Zam Zad; rw [ZfT, ZiE hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
lemma ZcF {u R T E t k next} (hB : Zu T R E = true) (ht : ZG u R T t)
    (hn : ∀ sx ∈ next, ZB u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    ZbM u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZV t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (Zd t.cuts) (Zd (t.kws.map Zx)) t.perms (Zd next) Ws hs = true →
    Zp u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold ZbM at hl
    cases h1 : Zkd u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZV t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (Zd t.cuts) (Zd (t.kws.map Zx)) t.perms (Zd next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact Zun hB ht hn h1
      · exact ZcF hB ht hn ss hs' hl st hst
def Znd (t : ZJ) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (ZV t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def ZH (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : ZJ)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List Zah)) (kwms : List (List KwM)) : Prop :=
  Zu T R E = true ∧ ZG u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = ZV t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = Zd t.cuts ∧ kwms = Zd (t.kws.map Zx)
lemma Zv {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : Zu T R E = true) (ht : ZG u R T t)
    (hc : Znd t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    ZH u R T E t n0 n1 blkM M N pow2N repM allM PM QM (Zd t.cuts) (Zd (t.kws.map Zx)) := by
  simp only [Znd, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
lemma Zf {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : ZH u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : Zp u T k next) (hnl : nl = next.length) (hnx : nx = Zd next)
    (h : ZbM u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    Zp u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact ZcF hB ht hI Wpart hs h
def ZdE (cs : List (List Nat)) (i : Nat) : Nat :=
  match Zby cs i with | some v => v | none => 0
def ZiT : List Nat → List Nat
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
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: ZiT ws
def Zga (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => Zga v n (v :: acc)
def ZbA (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := ZdE pal b
      ZbA pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := ZdE pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        ZbA pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            ZbA pal prev n rest2 (Zga prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else ZbA pal prev n rest (Zga prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := ZdE pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            ZbA pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            ZbA pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            ZbA pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            ZbA pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def Zb (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  ZbA pal 0 tokens (ZiT ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def ZX : List Sig := Zai [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (ZX.getD i.val zero)
lemma Zqc : List.ofFn (fun i : Fin 6 => ZX.getD i.val zero) = ZX := rfl
lemma sampled (r : Row) : List.ofFn (sample r) = ZX.map (bit r) := by rw [← Zqc, List.map_ofFn]; rfl
lemma Zne : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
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
lemma Zhh (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (ZC r (xN 0)).trans (Zbv 0 r)
  | ⟨1, _⟩ => exact (ZC r (xN 1)).trans (Zbv 1 r)
  | ⟨2, _⟩ => exact (ZC r (xN 2)).trans (Zbv 2 r)
  | ⟨3, _⟩ => exact (ZC r (xN 3)).trans (Zbv 3 r)
  | ⟨4, _⟩ => exact (ZC r (xN 4)).trans (Zbv 4 r)
  | ⟨5, _⟩ => exact (ZC r (xN 5)).trans (Zbv 5 r)
lemma Znf (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (Zhh r)
  rw [he]; exact Zne r
lemma ZiU (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [ZC]; simp only [fOf, Znf]
lemma ZjM (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates ZX).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← ZmP, ZiH _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def ZhY (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
lemma ZiV (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (ZhY b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [Zhh]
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
lemma ZjB (x : Fin 6 → Bool) :
    sample (ZhY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [ZiV]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
lemma ZjC {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates ZX).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates ZX).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← ZjB x]
  change (C.wires (List.ofFn (sample (ZhY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← ZjM C h C.output (ZhY (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', ZiU]
lemma Zng (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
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
      exact Zng g (hgs g (List.mem_cons_self ..)) a b hle hj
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
private lemma ZdF (gs : List Gate) (h : gs.countP ZL = 1) :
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
private lemma ZbN (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma ZbO (p q : Nat) (hle : p &&& q = p) :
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
private lemma ZdG {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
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
private lemma Zbt (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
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
private lemma ZiW (gs : List Gate) :
    gs.countP ZL + gs.countP (fun q => !ZL q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases ZL g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def Zkf (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
def ZF (T : Sig) : Nat → Nat → Nat → Finset Sig → Prop
  | 0, _, _, S => S = {T} ∧ proper T
  | n + 1, k, m, S => (S = {T} ∧ proper T) ∨
      (∃ (U : Finset Sig) (a b : Sig) (d : Nat), d < 2 ∧ 0 < k ∧ S = insert a (insert b U) ∧ proper a ∧ proper b ∧
        a ≠ b ∧ bin d a b ∉ insert a (insert b U) ∧ ZF T n (k - 1) m (insert (bin d a b) U)) ∨
      (∃ (U : Finset Sig) (a : Sig), 0 < m ∧ S = insert a U ∧ proper a ∧ neg a ∉ insert a U ∧
        ZF T n k (m - 1) (insert (neg a) U))
lemma ZF.ind {T : Sig} {motive : Nat → Nat → Finset Sig → Prop}
    (stop : ∀ k m, proper T → motive k m {T})
    (two : ∀ {k m U a b d}, d < 2 → 0 < k → proper a → proper b → a ≠ b → bin d a b ∉ insert a (insert b U) →
      motive (k - 1) m (insert (bin d a b) U) → motive k m (insert a (insert b U)))
    (one : ∀ {k m U a}, 0 < m → proper a → neg a ∉ insert a U → motive k (m - 1) (insert (neg a) U) →
      motive k m (insert a U)) :
    ∀ {n k m S}, ZF T n k m S → motive k m S := by
  intro n
  induction n with
  | zero => intro k m S h; obtain ⟨rfl, hp⟩ := h; exact stop k m hp
  | succ n ih =>
    intro k m S h
    rcases h with ⟨rfl, hp⟩ | ⟨U, a, b, d, hd, hk, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm, rfl, ha, hf, t⟩
    · exact stop k m hp
    · exact two hd hk ha hb hab hf (ih t)
    · exact one hm ha hf (ih t)
lemma ZF.stop' {T : Sig} (n k m : Nat) (hp : proper T) : ZF T n k m {T} := by
  cases n
  · exact ⟨rfl, hp⟩
  · exact Or.inl ⟨rfl, hp⟩
lemma ZF.two' {T : Sig} {n k m U a b d} (hd : d < 2) (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hf : bin d a b ∉ insert a (insert b U)) (t : ZF T n k m (insert (bin d a b) U)) :
    ZF T (n + 1) (k + 1) m (insert a (insert b U)) :=
  Or.inr (Or.inl ⟨U, a, b, d, hd, Nat.succ_pos _, rfl, ha, hb, hab, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
lemma ZF.one' {T : Sig} {n k m U a} (ha : proper a) (hf : neg a ∉ insert a U)
    (t : ZF T n k m (insert (neg a) U)) : ZF T (n + 1) k (m + 1) (insert a U) :=
  Or.inr (Or.inr ⟨U, a, Nat.succ_pos _, rfl, ha, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
lemma ZF.mono {T : Sig} : ∀ {n k m S}, ZF T n k m S → ∀ {k' m'}, k ≤ k' → m ≤ m' → ZF T n k' m' S := by
  intro n
  induction n with
  | zero => intro k m S h k' m' _ _; exact h
  | succ n ih =>
    intro k m S h k' m' hk hm
    rcases h with h | ⟨U, a, b, d, hd, hk0, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm0, rfl, ha, hf, t⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨U, a, b, d, hd, by omega, rfl, ha, hb, hab, hf, ih t (by omega) hm⟩)
    · exact Or.inr (Or.inr ⟨U, a, by omega, rfl, ha, hf, ih t hk (by omega)⟩)
lemma ZF.proper_mem {T : Sig} {n k m S} (h : ZF T n k m S) : ∀ x ∈ S, proper x := by
  refine ZF.ind (motive := fun _ _ S => ∀ x ∈ S, proper x) ?_ ?_ ?_ h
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
lemma ZF.size {T : Sig} {n k m S} (h : ZF T n k m S) : S.card ≤ k + 1 := by
  refine ZF.ind (motive := fun k _ S => S.card ≤ k + 1) ?_ ?_ ?_ h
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
lemma ZF.diff {T : Sig} {n k m S} (h : ZF T n k m S) :
    ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a := by
  refine ZF.ind (motive := fun _ _ S => ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a) ?_ ?_ ?_ h
  · intro _ _ _ r s hd; exact ⟨T, Finset.mem_singleton_self _, hd⟩
  · intro k m U a b d _ _ _ _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · by_cases ea : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), fun eb => hne ?_⟩
        rw [Zat, Zat, ea, eb]
      · exact ⟨a, Finset.mem_insert_self _ _, ea⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv), hne⟩
  · intro k m U a _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · refine ⟨a, Finset.mem_insert_self _ _, fun e => hne ?_⟩
      rw [Zal, Zal, e]
    · exact ⟨v, Finset.mem_insert_of_mem hv, hne⟩
def LeS (S : Finset Sig) (r s : Row) : Prop := ∀ e ∈ S, bit r e = true → bit s e = true
lemma ZcQ {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2) {r s : Row}
    (h : LeS (insert a (insert b U)) r s) : LeS (insert (bin d a b) U) r s := by
  intro e he hr
  rcases Finset.mem_insert.mp he with rfl | he
  · have ha := h a (Finset.mem_insert_self _ _)
    have hb := h b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    rw [Zat] at hr ⊢
    have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl
    · simp only [ite_true, Bool.and_eq_true] at hr ⊢; exact ⟨ha hr.1, hb hr.2⟩
    · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true] at hr ⊢
      exact hr.imp ha hb
  · exact h e (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he)) hr
lemma ZF.markov {T : Sig} {n k m S} (h : ZF T n k m S) :
    (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False) := by
  refine ZF.ind (motive := fun _ m S => (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False)) ?_ ?_ ?_ h
  · intro _ _ _
    refine ⟨fun _ r s hl hr => hl T (Finset.mem_singleton_self _) hr, ?_⟩
    intro _ r1 r2 _ _ h12 _ _ t1 t2 _ _
    rw [h12 T (Finset.mem_singleton_self _) t1] at t2; exact Bool.noConfusion t2
  · intro k m U a b d hd _ _ _ _ _ ih
    exact ⟨fun hm r s hl => ih.1 hm r s (ZcQ hd hl),
      fun hm r1 r2 r3 r4 h12 h23 h34 => ih.2 hm r1 r2 r3 r4 (ZcQ hd h12) (ZcQ hd h23) (ZcQ hd h34)⟩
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
        · rw [Zal, e2]; rfl
        · exact sub h12 e he hr
      have := mono r1 r2 l t1; rw [t2] at this; exact Bool.noConfusion this
    · have e3 : bit r3 a = true := ha h23 e2
      have l : LeS (insert (neg a) U) r3 r4 := by
        intro e he hr
        rcases Finset.mem_insert.mp he with rfl | he
        · rw [Zal, e3] at hr; exact Bool.noConfusion hr
        · exact sub h34 e he hr
      have := mono r3 r4 l t3; rw [t4] at this; exact Bool.noConfusion this
noncomputable def fmass (f : Row → Row) (S : Finset Sig) : Nat := ∑ s ∈ S, cost (Zl f (observe s))
lemma ZaY (f : Row → Row) (x : Sig) (V : Finset Sig) :
    fmass f (insert x V) ≤ cost (Zl f (observe x)) + fmass f V := by
  classical
  by_cases hx : x ∈ V
  · rw [Finset.insert_eq_of_mem hx]; omega
  · unfold fmass; rw [Finset.sum_insert hx]
lemma ZcG (f : Row → Row) {x : Sig} {V : Finset Sig} (hx : x ∉ V) :
    fmass f (insert x V) = cost (Zl f (observe x)) + fmass f V := by
  classical
  unfold fmass; rw [Finset.sum_insert hx]
lemma Zas (f : Row → Row) (a : Sig) :
    Zl f (observe (neg a)) = inv (Zl f (observe a)) := by
  rw [ZjH]; rfl
lemma ZF.contract {T : Sig} {n k m S} (h : ZF T n k m S) (f : Row → Row)
    (nc : ¬Zz (Zl f (observe T))) :
    ∀ {roots : List (Zw Row)} {p bank}, ZE true roots p bank →
      (∀ s ∈ S, Zm true bank (Zl f (observe s))) →
      ∃ q next, ZE true roots q next ∧ Zm true next (Zl f (observe T)) ∧ q + fmass f S ≤ p + k := by
  refine ZF.ind (motive := fun k _ S => ∀ {roots : List (Zw Row)} {p bank}, ZE true roots p bank →
      (∀ s ∈ S, Zm true bank (Zl f (observe s))) →
      ∃ q next, ZE true roots q next ∧ Zm true next (Zl f (observe T)) ∧ q + fmass f S ≤ p + k) ?_ ?_ ?_ h
  · intro k _ _ roots p bank hp hs
    refine ⟨p, bank, hp, hs T (Finset.mem_singleton_self _), ?_⟩
    unfold fmass; rw [Finset.sum_singleton]; simp only [cost, nc, ite_false]; omega
  · intro k m U a b d hd hk _ _ _ hf ih roots p bank hp hs
    have ha := hs a (Finset.mem_insert_self _ _)
    have hb := hs b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨q1, n1, r1, hz, inc, le1⟩ := Zdg roots d (Or.inl hd) hp ha hb
    rw [← Zbs, ← ZfR] at hz le1
    have hs' : ∀ s ∈ insert (bin d a b) U, Zm true n1 (Zl f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hz
      · exact inc _ (hs s (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm)))
    obtain ⟨q, nx, r2, hT, le2⟩ := ih r1 hs'
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [ZcG f hu] at le2
    have m1 := ZaY f a (insert b U)
    have m2 := ZaY f b U
    exact ⟨q, nx, r2, hT, by omega⟩
  · intro k m U a _ _ hf ih roots p bank hp hs
    have hs' : ∀ s ∈ insert (neg a) U, Zm true bank (Zl f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · rw [Zas]; exact ZaT rfl (hs a (Finset.mem_insert_self _ _))
      · exact hs s (Finset.mem_insert_of_mem hm)
    obtain ⟨q, nx, r2, hT, le2⟩ := ih hp hs'
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [ZcG f hu, Zas, Zdl] at le2
    have m1 := ZaY f a U
    exact ⟨q, nx, r2, hT, by omega⟩
def ZaZ (T Tp : Nat) : Bool := Nat.blt T (2 ^ 64) && (Nat.beq T Tp || Nat.beq T (Nat.xor Tp full))
lemma ZdH {x : Nat} : W (Nat.xor x full) = neg (W x) := by
  apply Zap; intro r; rw [Zal, ZC, ZC, ZaW]
  have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
  rw [hfr]; cases x.testBit r.val <;> rfl
lemma ZcR {T Tp : Nat} (h : ZaZ T Tp = true) : W T = W Tp ∨ W T = neg (W Tp) := by
  simp only [ZaZ, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with e | e
  · exact Or.inl (by rw [Nat.eq_of_beq_eq_true e])
  · exact Or.inr (by rw [Nat.eq_of_beq_eq_true e, ZdH])
lemma Zhi {T Tp : Nat} (h : ZaZ T Tp = true) (f : Row → Row) {bank : List (Zw Row)}
    (ha : Zm true bank (Zl f (observe (W T)))) : Zm true bank (Zl f (observe (W Tp))) := by
  rcases ZcR h with e | e
  · rwa [← e]
  · rw [e, Zas] at ha
    have := ZaT rfl ha; rwa [ZaP] at this
lemma Zuo {T Tp : Nat} (h : ZaZ T Tp = true) (f : Row → Row)
    (nc : ¬Zz (Zl f (observe (W Tp)))) : ¬Zz (Zl f (observe (W T))) := by
  rcases ZcR h with e | e
  · rwa [e]
  · rw [e, Zas]; intro hc; exact nc (ZaP (Zl f (observe (W Tp))) ▸ Zax hc)
def Zdo (k : Nat) (l : List Nat) (c : Zah) : Bool :=
  match ZaG true c.1 c.2.2.2 l 0 with
  | none => false
  | some s0 => Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s0)
lemma Zkg (f : Row → Row) {l : List Nat} (nd : (l.map W).Nodup) :
    fmass f (l.map W).toFinset = mass (l.map (RF f)) := by
  classical
  unfold fmass mass
  rw [List.sum_toFinset _ nd, List.map_map, List.map_map]
  rfl
lemma ZnY {R : List Nat} {T Tp k : Nat} {l : List Nat} {c : Zah} (hc : Zch true R Tp c) (hr : ZaZ T Tp = true)
    (nd : (l.map W).Nodup) (h : Zdo k l c = true) : ∀ n m, ¬ZF (W T) n k m (l.map W).toFinset := by
  intro n m run
  obtain ⟨f, roots, bank, dom, nc, hreach, hP, lo⟩ := hc
  unfold Zdo at h
  cases hr0 : ZaG true c.1 c.2.2.2 l 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h
    simp only [Nat.blt_eq, Nat.add_eq] at h
    obtain ⟨h1, hs0⟩ := Zbx dom hP l 0 s0 hr0
    have hs : ∀ s ∈ (l.map W).toFinset, Zm true bank (Zl f (observe s)) := by
      intro s hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      exact h1 x hx
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract f (Zuo hr f nc) hreach hs
    have hb := lo q nx r2 (Zhi hr f hT)
    rw [Zkg f nd] at le2
    have := ZjJ dom l
    omega
def tbP (w r : Nat) : Bool := ZcB w (Nat.pow 2 r)
lemma Znh (w r : Nat) : tbP w r = w.testBit r := ZaL w r
def ZhZ (T m p q : Nat) (l : List Nat) : Bool :=
  Nat.blt p 64 && Nat.blt q 64 && tbP T p && !(tbP T q) &&
  l.all (fun e => bif Nat.beq m 0 then (!(tbP e p) || tbP e q) else (tbP e p == tbP e q))
lemma ZiX {T k m p q : Nat} {l : List Nat} (h : ZhZ T m p q l = true) :
    ∀ n, ¬ZF (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [ZhZ, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', List.all_eq_true, Znh] at h
  obtain ⟨⟨⟨⟨hp, hq⟩, tp⟩, tq⟩, hl⟩ := h
  let r : Row := ⟨p, hp⟩
  let s : Row := ⟨q, hq⟩
  have tr : bit r (W T) = true := (ZC r T).trans tp
  have ts : bit s (W T) = false := (ZC s T).trans tq
  cases hm : Nat.beq m 0
  · obtain ⟨v, hv, hne⟩ := run.diff r s (by rw [tr, ts]; exact Bool.noConfusion)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have c := hl x hx
    simp only [hm, Bool.cond_false, beq_iff_eq] at c
    exact hne (by rw [ZC, ZC]; exact c)
  · have lr : LeS (l.map W).toFinset r s := by
      intro e he hre
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      have c := hl x hx
      simp only [hm, Bool.cond_true, Bool.or_eq_true, Bool.not_eq_true'] at c
      rw [ZC] at hre ⊢
      rcases c with c | c
      · change x.testBit p = true at hre; rw [c] at hre; exact Bool.noConfusion hre
      · exact c
    have := (run.markov).1 (Nat.eq_of_beq_eq_true hm) r s lr tr
    rw [ts] at this; exact Bool.noConfusion this
def ZdI (T m c : Nat) (l : List Nat) : Bool :=
  let r1 := c % 64
  let r2 := c / 64 % 64
  let r3 := c / 4096 % 64
  let r4 := c / 262144 % 64
  Nat.ble m 1 && tbP T r1 && !(tbP T r2) && tbP T r3 && !(tbP T r4) &&
  l.all (fun e => (!(tbP e r1) || tbP e r2) && (!(tbP e r2) || tbP e r3) && (!(tbP e r3) || tbP e r4))
lemma Zhj {T k m c : Nat} {l : List Nat} (h : ZdI T m c l = true) :
    ∀ n, ¬ZF (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [ZdI, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', List.all_eq_true, Znh, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hm, t1⟩, t2⟩, t3⟩, t4⟩, hl⟩ := h
  have l64 : ∀ x, x % 64 < 64 := fun x => Nat.mod_lt _ (by omega)
  let r1 : Row := ⟨c % 64, l64 _⟩
  let r2 : Row := ⟨c / 64 % 64, l64 _⟩
  let r3 : Row := ⟨c / 4096 % 64, l64 _⟩
  let r4 : Row := ⟨c / 262144 % 64, l64 _⟩
  have le : ∀ (i j : Row), (∀ x ∈ l, x.testBit i.val = true → x.testBit j.val = true) → LeS (l.map W).toFinset i j := by
    intro i j hij e he hre
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    rw [ZC] at hre ⊢; exact hij x hx hre
  have imp : ∀ {a b : Bool}, (a = false ∨ b = true) → a = true → b = true := by
    intro a b h ha; rcases h with h | h
    · rw [ha] at h; exact Bool.noConfusion h
    · exact h
  exact (run.markov).2 hm r1 r2 r3 r4
    (le r1 r2 fun x hx => imp (hl x hx).1.1) (le r2 r3 fun x hx => imp (hl x hx).1.2) (le r3 r4 fun x hx => imp (hl x hx).2)
    ((ZC _ _).trans t1) ((ZC _ _).trans t2) ((ZC _ _).trans t3) ((ZC _ _).trans t4)
def Zbg (w : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => bif Nat.beq x w then xs else x :: Zbg w xs
def ZjN (s : List Nat) (k m a b : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  [0, 1].flatMap fun o =>
    let z := nb o a b
    bif Nat.beq z 0 || Nat.beq z full || ZT z s then [] else
    [true, false].flatMap fun ka => [true, false].map fun kb => (z :: kept ka a (kept kb b rest), k - 1, m)
def ZjO (s : List Nat) (k m a : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  let z := Nat.xor a full
  bif ZT z s then [] else
  [true, false].map fun ka => (z :: kept ka a rest, k, m - 1)
def ZbZ (s : List Nat) (k m : Nat) : List (List Nat × Nat × Nat) :=
  (bif Nat.blt 0 k then s.flatMap (fun a => s.flatMap (fun b =>
      bif Nat.blt a b then ZjN s k m a b (Zbg b (Zbg a s)) else [])) else []) ++
  (bif Nat.blt 0 m then s.flatMap (fun a => ZjO s k m a (Zbg a s)) else [])
abbrev Zk := List Nat × Nat × Nat
def Zca (T : Nat) (cuts : List Zah) (D : List Zk) (CH : List Nat) (kid : List Nat) (k m h : Nat) : Bool :=
  bif Nat.blt h cuts.length then (match nth cuts h with | some c => Zdo k kid c | none => false) else
  let h1 := h - cuts.length
  bif Nat.blt h1 D.length then (match nth D h1 with
    | some e => Nat.ble k e.2.1 && Nat.ble m e.2.2 && Nat.beq e.1.length kid.length && kid.all (fun x => ZT x e.1)
    | none => false) else
  let h2 := h1 - D.length
  bif Nat.blt h2 4096 then ZhZ T m (h2 / 64) (h2 % 64) kid else
  match nth CH (h2 - 4096) with
  | some c => ZdI T m c kid
  | none => false
def Zia (T : Nat) (CP : List Nat) (kid : List Nat) (m : Nat) : Bool :=
  CP.any (fun c => bif Nat.blt c 4096 then ZhZ T m (c / 64) (c % 64) kid else ZdI T m (c - 4096) kid)
def Zbp (T : Nat) (cuts : List Zah) (D : List Zk) (CH CP : List Nat) : List (List Nat × Nat × Nat) → List Nat → Option (List Nat)
  | [], hs => some hs
  | (kid, k, m) :: ks, hs =>
    bif Nat.blt (k + 1) kid.length || Zia T CP kid m then Zbp T cuts D CH CP ks hs else
    match hs with
    | [] => none
    | h :: hs' => bif Zca T cuts D CH kid k m h then Zbp T cuts D CH CP ks hs' else none
def Zib (T : Nat) (cuts : List Zah) (D : List Zk) (CH CP : List Nat) (e : Zk) (hs : List Nat) : Option (List Nat) :=
  bif asc e.1 && !(ZT T e.1) then Zbp T cuts D CH CP (ZbZ e.1 e.2.1 e.2.2) hs else none
def Zdt (T : Nat) (cuts : List Zah) (D : List Zk) (CH CP : List Nat) : List Zk → List Nat → Bool
  | [], _ => true
  | e :: es, hs => match Zib T cuts D CH CP e hs with
    | none => false
    | some hs' => Zdt T cuts D CH CP es hs'
def Zpm (WS : List (List Nat)) (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, c => bif Nat.beq c 0 then [] else ZdE WS (c % B - 1) :: Zpm WS B f (c / B)
def Zo (WS : List (List Nat)) (B t : Nat) (cs : List Nat) : List Zk :=
  cs.map (fun c => (Zpm WS B 16 (c / 4), t - c % 4, c % 4))
def unW (n : Nat) : Nat → List Nat
  | 0 => []
  | f + 1 => n % 18446744073709551616 :: unW (n / 18446744073709551616) f
def Zn (nc nD : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | p, h :: hs =>
    bif Nat.ble 1048576 h then (nc + (p + (h - 1048576) - 128)) :: Zn nc nD (p + (h - 1048576) - 128) hs
    else h :: Zn nc nD (bif Nat.ble nc h && Nat.blt h (nc + nD) then h - nc else p) hs
def Zpn (T : Nat) (e : Zk) : Prop := ∀ n, ¬ZF (W T) n e.2.1 e.2.2 (e.1.map W).toFinset
def Ze (T : Nat) (D : List Zk) : Prop := ∀ e ∈ D, Zpn T e
lemma ZdJ (T : Nat) : Ze T [] := fun _ h => by cases h
lemma Za {T D1 D2} (h1 : Ze T D1) (h2 : Ze T D2) : Ze T (D1 ++ D2) := by
  intro e he; rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact h2 e h
lemma ZbG {T cuts D CH CP} : ∀ (ks : List (List Nat × Nat × Nat)) (hs r : List Nat),
    Zbp T cuts D CH CP ks hs = some r → ∀ x ∈ ks, (Nat.blt (x.2.1 + 1) x.1.length || Zia T CP x.1 x.2.2) = true ∨
      ∃ h, Zca T cuts D CH x.1 x.2.1 x.2.2 h = true
  | [], _, _, _ => fun _ hx => by cases hx
  | (kid, k, m) :: ks, hs, r, hc => by
    intro x hx
    unfold Zbp at hc
    cases he : (Nat.blt (k + 1) kid.length || Zia T CP kid m)
    · rw [he] at hc; simp only [Bool.cond_false] at hc
      cases hs with
      | nil => cases hc
      | cons h hs' =>
        simp only at hc
        cases hh : Zca T cuts D CH kid k m h
        · rw [hh] at hc; cases hc
        · rw [hh] at hc; simp only [Bool.cond_true] at hc
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inr ⟨h, hh⟩
          · exact ZbG ks hs' r hc x hx
    · rw [he] at hc; simp only [Bool.cond_true] at hc
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl he
      · exact ZbG ks hs r hc x hx
lemma ZnZ {R : List Nat} {Tp T : Nat} {cuts : List Zah} {D : List Zk} {CH CP : List Nat}
    (hraw : ZaZ T Tp = true) (hcuts : ∀ x ∈ cuts, Zch true R Tp x) (hD : Ze T D)
    {kid : List Nat} {k m : Nat} (nd : (kid.map W).Nodup)
    (h : (Nat.blt (k + 1) kid.length || Zia T CP kid m) = true ∨ ∃ h, Zca T cuts D CH kid k m h = true) :
    ∀ n, ¬ZF (W T) n k m (kid.map W).toFinset := by
  intro n run
  rcases h with h | ⟨hh, h⟩
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · have := run.size
      rw [List.toFinset_card_of_nodup nd, List.length_map] at this
      simp only [Nat.blt_eq] at h; omega
    · obtain ⟨c, _, hc⟩ := List.any_eq_true.mp h
      cases hb : Nat.blt c 4096
      · rw [hb] at hc; exact Zhj hc n run
      · rw [hb] at hc; exact ZiX hc n run
  unfold Zca at h
  cases hb : Nat.blt hh cuts.length
  · rw [hb] at h; simp only [Bool.cond_false] at h
    cases hb1 : Nat.blt (hh - cuts.length) D.length
    · rw [hb1] at h; simp only [Bool.cond_false] at h
      cases hb2 : Nat.blt (hh - cuts.length - D.length) 4096
      · rw [hb2] at h; simp only [Bool.cond_false] at h
        cases hn : nth CH (hh - cuts.length - D.length - 4096) with
        | none => rw [hn] at h; exact Bool.noConfusion h
        | some c => rw [hn] at h; exact Zhj h n run
      · rw [hb2] at h; simp only [Bool.cond_true] at h
        exact ZiX h n run
    · rw [hb1] at h; simp only [Bool.cond_true] at h
      cases hn : nth D (hh - cuts.length) with
      | none => rw [hn] at h; exact Bool.noConfusion h
      | some e =>
        rw [hn] at h
        simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨hk, hm⟩, hl⟩, hsub⟩ := h
        have de := hD e (ZbB hn)
        have sub : (kid.map W).toFinset ⊆ (e.1.map W).toFinset := by
          intro v hv
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          have := hsub x hx
          simp only [ZT, List.any_eq_true] at this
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
      exact ZnY (hcuts c (ZbB hn)) hraw nd h n m run
lemma Zck {w : Nat} (hw : w < 2 ^ 64) : ∀ (l : List Nat), (∀ x ∈ l, x < 2 ^ 64) →
    (Zbg w l).map W = (l.map W).erase (W w)
  | [], _ => rfl
  | x :: xs, h => by
    have ih := Zck hw xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases e : x = w
    · subst e; simp only [Zbg, Nat.beq_refl, Bool.cond_true, List.map_cons, List.erase_cons_head]
    · have ne : W x ≠ W w := fun h' => e (ZcP (h x (List.mem_cons_self ..)) hw h')
      simp only [Zbg, nbeq e, Bool.cond_false, List.map_cons]
      rw [List.erase_cons_tail (by simpa only [beq_iff_eq] using ne), ih]
lemma ZiY (w : Nat) : ∀ (l : List Nat), ∀ x ∈ Zbg w l, x ∈ l
  | [], _, h => by cases h
  | y :: ys, x, h => by
    unfold Zbg at h
    cases hb : Nat.beq y w
    · rw [hb] at h; simp only [Bool.cond_false] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ZiY w ys x h)
    · rw [hb] at h; simp only [Bool.cond_true] at h
      exact List.mem_cons_of_mem _ h
lemma Zni {d : Nat} (hd : d < 2) (a b : Sig) : bin d a b = bin d b a := by
  have : d = 0 ∨ d = 1 := by omega
  rcases this with rfl | rfl
  · simp only [bin, ite_true, BitVec.and_comm]
  · simp only [bin, Nat.reduceEqDiff, ite_false, ite_true, BitVec.or_comm]
lemma ZjP {z : Nat} {s : List Nat} (h : z ∈ s) : ZT z s = true :=
  List.any_eq_true.mpr ⟨z, h, Nat.beq_refl z⟩
lemma Zoa (X : Sig) (U : Finset Sig) :
    (if decide (X ∈ U) then insert X (U.erase X) else U.erase X) = U := by
  by_cases h : X ∈ U
  · simp only [decide_eq_true h, ite_true, Finset.insert_erase h]
  · simp only [decide_eq_false h, Bool.false_eq_true, ite_false, Finset.erase_eq_of_notMem h]
lemma ZiZ {z : Nat} {s : List Nat} (h : W z ∉ (s.map W).toFinset) : ZT z s = false := by
  cases hm1 : ZT z s
  · rfl
  · obtain ⟨w, hw, ew⟩ := List.any_eq_true.mp hm1
    exact absurd (List.mem_toFinset.mpr (List.mem_map_of_mem hw)) (by rw [Nat.eq_of_beq_eq_true ew]; exact h)
lemma Zkh {R : List Nat} {Tp T : Nat} {cuts : List Zah} {D : List Zk} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaZ T Tp = true) (hcuts : ∀ x ∈ cuts, Zch true R Tp x) (hD : Ze T D)
    {e : Zk} {hs r : List Nat} (h : Zib T cuts D CH CP e hs = some r) : Zpn T e := by
  classical
  obtain ⟨s, k, m⟩ := e
  unfold Zib at h
  cases hst : (asc s && !(ZT T s))
  · rw [hst] at h; cases h
  rw [hst] at h; simp only [Bool.cond_true] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hst
  obtain ⟨hasc, hTs⟩ := hst
  obtain ⟨snd, swnd⟩ := Zhe hasc
  have s64 := (ZiJ hasc).2
  have allk := ZbG _ hs r h
  have memS : ∀ {A : Sig}, A ∈ (s.map W).toFinset → ∃ a ∈ s, W a = A := by
    intro A hA; exact List.mem_map.mp (List.mem_toFinset.mp hA)
  have kill : ∀ x ∈ ZbZ s k m, (x.1.map W).Nodup → ∀ n, ¬ZF (W T) n x.2.1 x.2.2 (x.1.map W).toFinset :=
    fun x hx nd => ZnZ hraw hcuts hD nd (allk x hx)
  have s64' : ∀ x ∈ s, x < 2 ^ 64 := s64
  intro n run
  cases n with
  | zero =>
    obtain ⟨eq, _⟩ := run
    have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [ZcP (s64 a ha) hT ea] at ha
    rw [ZjP ha] at hTs; exact Bool.noConfusion hTs
  | succ n =>
  rcases run with ⟨eq, _⟩ | ⟨U, A, B, d, hd, hk, hS, hA, hB, hAB, hf, tail⟩ | ⟨U, A, hm, hS, hA, hf, tail⟩
  · have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [ZcP (s64 a ha) hT ea] at ha
    rw [ZjP ha] at hTs; exact Bool.noConfusion hTs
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
        rw [ZfT]; rcases hcase with ⟨ex, ey⟩ | ⟨ex, ey⟩
        · rw [ex, ey]
        · rw [ex, ey, Zni hd]
      have hf' : W (nb d x y) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
      let rest := Zbg y (Zbg x s)
      let ka := decide (W x ∈ U)
      let kb := decide (W y ∈ U)
      let kid : List Nat × Nat × Nat := (nb d x y :: kept ka x (kept kb y rest), k - 1, m)
      have rest_map : rest.map W = ((s.map W).erase (W x)).erase (W y) := by
        have h1 := Zck (s64 x hx) s s64'
        have h2 := Zck (s64 y hy) (Zbg x s) (fun t ht => s64 t (ZiY _ _ t ht))
        rw [h1] at h2; exact h2
      have kmem : kid ∈ ZbZ s k m := by
        unfold ZbZ
        apply List.mem_append_left
        rw [Nat.blt_eq.mpr hk]; simp only [Bool.cond_true]
        refine List.mem_flatMap.mpr ⟨x, hx, List.mem_flatMap.mpr ⟨y, hy, ?_⟩⟩
        rw [Nat.blt_eq.mpr hxy]; simp only [Bool.cond_true]
        unfold ZjN
        refine List.mem_flatMap.mpr ⟨d, by have : d = 0 ∨ d = 1 := by omega
                                           rcases this with rfl | rfl <;> simp, ?_⟩
        have c1 : (Nat.beq (nb d x y) 0 || Nat.beq (nb d x y) full || ZT (nb d x y) s) = false := by
          simp only [Bool.or_eq_false_iff]
          exact ⟨⟨nbeq fun e => zp.1 (by rw [Zeq, e]; rfl), nbeq fun e => zp.2 (by rw [Zeq, e, ZmS])⟩, ZiZ hf'⟩
        dsimp only; rw [c1]; simp only [Bool.cond_false]
        exact List.mem_flatMap.mpr ⟨ka, by cases ka <;> simp, List.mem_map.mpr ⟨kb, by cases kb <;> simp, rfl⟩⟩
      have kmap : kid.1.map W = W (nb d x y) :: kept ka (W x) (kept kb (W y) (((s.map W).erase (W x)).erase (W y))) := by
        simp only [kid, List.map_cons, Zcd, ← rest_map]
      have restS : (((s.map W).erase (W x)).erase (W y)).toFinset = (U.erase (W x)).erase (W y) := by
        rw [Zbo (swnd.erase _), Zbo swnd, Seq]
        ext j; simp only [Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
               fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
      have hxy' : W x ≠ W y := fun e => (Nat.ne_of_lt hxy) (ZcP (s64 x hx) (s64 y hy) e)
      have kfin : (kid.1.map W).toFinset = insert (bin d (W a) (W b)) U := by
        rw [kmap, List.toFinset_cons, ZaQ, ZaQ, restS, Zeq]
        congr 1
        exact ZaK (W x) (W y) U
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
    have Zeq : neg (W a) = W (Nat.xor a full) := ZdH.symm
    have hf' : W (Nat.xor a full) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
    let rest := Zbg a s
    let ka := decide (W a ∈ U)
    let kid : List Nat × Nat × Nat := (Nat.xor a full :: kept ka a rest, k, m - 1)
    have rest_map : rest.map W = (s.map W).erase (W a) := Zck (s64 a ha) s s64'
    have kmem : kid ∈ ZbZ s k m := by
      unfold ZbZ
      apply List.mem_append_right
      rw [Nat.blt_eq.mpr hm]; simp only [Bool.cond_true]
      refine List.mem_flatMap.mpr ⟨a, ha, ?_⟩
      unfold ZjO
      dsimp only; rw [ZiZ hf']; simp only [Bool.cond_false]
      exact List.mem_map.mpr ⟨ka, by cases ka <;> simp, rfl⟩
    have kmap : kid.1.map W = W (Nat.xor a full) :: kept ka (W a) ((s.map W).erase (W a)) := by
      simp only [kid, List.map_cons, Zcd, ← rest_map]
    have kfin : (kid.1.map W).toFinset = insert (neg (W a)) U := by
      rw [kmap, List.toFinset_cons, ZaQ, Zbo swnd, hS, Zeq]
      congr 1
      rw [Finset.erase_insert_eq_erase]
      exact Zoa (W a) U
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
lemma Zja {R : List Nat} {Tp T : Nat} {cuts : List Zah} {D : List Zk} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaZ T Tp = true) (hcuts : ∀ x ∈ cuts, Zch true R Tp x) (hD : Ze T D) :
    ∀ (D' : List Zk) (hs : List Nat), Zdt T cuts D CH CP D' hs = true → Ze T D'
  | [], _, _ => ZdJ T
  | e :: es, hs, h => by
    unfold Zdt at h
    cases hst : Zib T cuts D CH CP e hs with
    | none => rw [hst] at h; exact Bool.noConfusion h
    | some hs' =>
      rw [hst] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Zkh hT hraw hcuts hD hst
      · exact Zja hT hraw hcuts hD es hs' h x hx
lemma Zdk {l : List Sig} {i : Nat} {x : Sig} (h : l.getD i zero = x) (hx : x ≠ zero) : x ∈ l := by
  rw [List.getD_eq_getElem?_getD] at h
  cases e : l[i]? with
  | none => rw [e] at h; exact absurd h.symm hx
  | some y => rw [e] at h; simp only [Option.getD_some] at h; rw [← h]; exact List.mem_of_getElem? e
lemma Zki (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper (gv w g)) (hn : gv w g ∉ w) :
    (ZL g = false ∧ ∃ d a b, d < 2 ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ gv w g = bin d a b) ∨
    (ZL g = true ∧ ∃ a ∈ w, proper a ∧ gv w g = neg a) := by
  cases hg : ZL g
  · left
    refine ⟨rfl, ?_⟩
    have e : w.map (nrm false) = w := by
      conv_rhs => rw [← List.map_id w]
      exact List.map_congr_left (fun a _ => ZbJ a)
    have r := ZnT false w g h (fun _ => hg)
    rw [e] at r
    rcases r with r | ⟨_, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
    · unfold ZaJ represented at r; rw [ZbJ] at r
      exact absurd hp (r.resolve_left hn)
    · rw [ZbJ] at eq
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
      have pa := Zcc hp
      exact ⟨w.getD i zero, Zdk rfl pa.1, pa, rfl⟩
lemma Zob {T : Sig} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper T) (hout : T ∈ execute gs w) :
    ∃ n S, ZF T n (gs.countP (fun g => !ZL g)) (gs.countP ZL) S ∧ ∀ a ∈ S, a ∈ w := by
  classical
  induction gs generalizing w with
  | nil => exact ⟨0, {T}, ZF.stop' 0 _ _ hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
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
      rcases Zki w g (legal g (List.mem_cons_self ..)) zp hzw with ⟨hg, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩ | ⟨hg, a, ha, pa, eq⟩
      · rw [hg]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        refine ⟨n + 1, insert a (insert b (S.erase z)), ?_, ?_⟩
        · apply ZF.two' hd pa pb hab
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
        · apply ZF.one' pa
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
lemma ZjD {T p0 p1 p2 p3 : Nat} (hnm : Zkf T p0 p1 p2 p3 = true) (C : Circuit)
    (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) : 2 ≤ C.gates.countP ZL := by
  classical
  simp only [Zkf, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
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
      rw [correct]; unfold fOf; have := Zne ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP ZL) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, ZL g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        ZaH C.gates (Zbf C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (ZbO p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP ZL = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := ZdF C.gates h1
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
        ZaH pre (Zbf pre lgpre hpre) (x p0) (x p1) rfl (ZbO p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        ZaH pre (Zbf pre lgpre hpre) (x p1) (x p2) rfl (ZbO p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        ZaH pre (Zbf pre lgpre hpre) (x p2) (x p3) rfl (ZbO p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [ZbN, ZbN]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [ZbN, ZbN]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := Zbt g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := Zbt g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := ZdG l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply ZaH post (Zbf post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := Zbt g hgop hpre01 hv1
        have hstep01 := ZdG l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply ZaH post (Zbf post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  exact twoNots
lemma Zdu {T Tp V Lf p0 p1 p2 p3 : Nat} {E}
    (hraw : ZaZ T Tp = true) (hnm : Zkf T p0 p1 p2 p3 = true)
    (hB : Zu Tp [0, 1, 2, 3, 4, 5] E = true) (hf : ZP true [0, 1, 2, 3, 4, 5] Tp Lf) (hV : V ≤ Lf + 3)
    (hroot : Ze T [([0, 1, 2, 3, 4, 5].map xN, V - 3, 2)])
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have two := ZjD hnm C legal correct
  have hsum := ZiW C.gates
  have b := ZbK hB
  have hT64 : T < 2 ^ 64 := by simp only [ZaZ, Bool.and_eq_true, Nat.blt_eq] at hraw; exact hraw.1
  have pT : proper (W T) := by
    rcases ZcR hraw with e | e
    · rw [e]; exact b.2.2.2.2.2
    · rw [e]; apply Zcc; rw [ZiF]; exact b.2.2.2.2.2
  have goalEq : (execute C.gates ZX).getD C.output zero = W T := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (ZjM C legal C.output r).trans ((correct (sample r)).trans (ZiU T r).symm)
  obtain ⟨n, S, run, sub⟩ := Zob C.gates ZX legal pT (Zdk goalEq pT.1)
  have eqS : S = ZX.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha)
      have hd' : bit r (W T) ≠ bit s (W T) := by
        rcases ZcR hraw with e | e
        · rwa [e]
        · rw [e, Zal, Zal]; intro h'; exact hd (by simpa only [Bool.not_inj_iff] using h')
      obtain ⟨v, hv, hne⟩ := run.diff r s hd'
      by_cases veq : v = a
      · exact veq ▸ hv
      · exact absurd (iso v (sub v hv) veq) hne
  rw [eqS] at run
  by_cases m3 : 3 ≤ C.gates.countP ZL
  · have nc : ¬Zz (Zl id (observe (W T))) := Zbd pT
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract id nc (ZE.start (u := true) (roots := ZX.map observe))
      (fun s hs => Or.inl (List.mem_map_of_mem (List.mem_toFinset.mp hs)))
    have := hf q nx r2 (Zhi hraw id hT)
    omega
  · have m2 : C.gates.countP ZL = 2 := by omega
    rw [m2] at run
    have run' := run.mono (k' := V - 3) (m' := 2) (by omega) (Nat.le_refl _)
    have e : (([0, 1, 2, 3, 4, 5].map xN).map W).toFinset = ZX.toFinset := by
      simp only [ZX, Zai, List.map_map]; rfl
    exact hroot _ (List.mem_singleton_self _) n (by rw [e]; exact run')
def w0 : Nat := 0xf0f0f0f0f0f0f0f0
def w1 : Nat := 0xffff0000ffff0000
def w2 : Nat := 0xaaaaaaaaaaaaaaaa
def w3 : Nat := 0xcccccccccccccccc
def w4 : Nat := 0xff00ff00ff00ff00
def w5 : Nat := 0xffffffff00000000
def w6 : Nat := 0x3333333333333333
def w7 : Nat := 0xfff0fff0fff0fff0
def w8 : Nat := 0xcccccccc00000000
def w9 : Nat := 0xffffff00ffffff00
def w10 : Nat := 0xc0c0c0c0c0c0c0c0
def w11 : Nat := 0xfffff0f0fffff0f0
def w12 : Nat := 0xa0a0a0a0a0a0a0a0
def w13 : Nat := 0x33333333ffffffff
def w14 : Nat := 0x8888888888888888
def w15 : Nat := 0xff000000ff00
def w16 : Nat := 0xfcfcfcfcfcfcfcfc
def w17 : Nat := 0xeaeaeaeaeaeaeaea
def w18 : Nat := 0xffffaaaaffffaaaa
def w19 : Nat := 0x3030303030303030
def w20 : Nat := 0xe0e0e0e0e0e0e0e0
def w21 : Nat := 0xcc00cc00cc00cc00
def w22 : Nat := 0xf0f00000f0f00000
def w23 : Nat := 0xccccc0c0ccccc0c0
def w24 : Nat := 0xcc00cc00cc00cc
def w25 : Nat := 0xfffffff0fffffff0
def w26 : Nat := 0xfafafafafafafafa
def w27 : Nat := 0xaaaaa0a0aaaaa0a0
def w28 : Nat := 0xeeeeeeeeeeeeeeee
def w29 : Nat := 0xffff3333ffff3333
def w30 : Nat := 0xffa0ffa0ffa0ffa0
def w31 : Nat := 0xffc0ffc0ffc0ffc0
def w32 : Nat := 0xf000f000f000f000
def w33 : Nat := 0xffaaffaaffaaffaa
def w34 : Nat := 0xf000f000f000f0
def w35 : Nat := 0xa8a8a8a8a8a8a8a8
def w36 : Nat := 0xf0f00000f0f0
def w37 : Nat := 0xecececececececec
def w38 : Nat := 0xffffa0a0ffffa0a0
def w39 : Nat := 0xc0c0c0c000000000
def w40 : Nat := 0x303030303030303
def w41 : Nat := 0xf030f030f030f030
def w42 : Nat := 0x2222222222222222
def w43 : Nat := 0xf0f03030f0f03030
def w44 : Nat := 0xff000000ff000000
def w45 : Nat := 0xf3f3f3f3f3f3f3f3
def w46 : Nat := 0xff000000ff0000
def w47 : Nat := 0xffffc0c0ffffc0c0
def w48 : Nat := 0xf0f0f000f0f0f000
def w49 : Nat := 0xeeeeeeee00000000
def w50 : Nat := 0xfcfcfcfc00000000
def w51 : Nat := 0xff00aa00ff00aa
def w52 : Nat := 0xccc0ccc0ccc0ccc
def w53 : Nat := 0x8888888800000000
def w54 : Nat := 0xcccccc00cccccc00
def w55 : Nat := 0xffffccccffffcccc
def w56 : Nat := 0xcccc0000cccc0000
def w57 : Nat := 0xffff3030ffff3030
def w58 : Nat := 0xf0000000f
def w59 : Nat := 0xfafafafa00000000
def w60 : Nat := 0x3030303ffffffff
def w61 : Nat := 0xeaeaeaea00000000
def w62 : Nat := 0xf000f000f000f00
def w63 : Nat := 0xf0f0c0c0f0f0c0c0
def w64 : Nat := 0xbbbbbbbbbbbbbbbb
def w65 : Nat := 0x8080808080808080
def w66 : Nat := 0x3300330033003300
def w67 : Nat := 0xffffcccc00000000
def w68 : Nat := 0xffff3333ffffffff
def w69 : Nat := 0xeaeaeaeaaaaaaaaa
def w70 : Nat := 0xc0c0c0c0c0c0c0c
def w71 : Nat := 0x333300003333
def w72 : Nat := 0xc8c8c8c8c8c8c8c8
def w73 : Nat := 0xf0f0a0a0f0f0a0a0
def w74 : Nat := 0xecececec00000000
def w75 : Nat := 0x3030f0f03030f0f0
def w76 : Nat := 0xfcfcfcfcf0f0f0f0
def w77 : Nat := 0x1313131313131313
def w78 : Nat := 0xa8a8a8a8a0a0a0a0
def w79 : Nat := 0xc8c8c8c800000000
def w80 : Nat := 0xe0e0e0e0a0a0a0a0
def w81 : Nat := 0xeeeee0e0eeeee0e0
def w82 : Nat := 0x3333330033333300
def w83 : Nat := 0x3333ffffffff
def w84 : Nat := 0xccccc0c000000000
def w85 : Nat := 0xaa00aa00aa00aa00
def w86 : Nat := 0xfc30fc30fc30fc30
def w87 : Nat := 0x3333000033330000
def w88 : Nat := 0xfffffafafffffafa
def w89 : Nat := 0xf3f3f3f3ffffffff
def w90 : Nat := 0xf0f000f0f0f000f0
def w91 : Nat := 0xff000f00ff000f00
def w92 : Nat := 0x8a8a8a8a8a8a8a8a
def w93 : Nat := 0xfffffcfcfffffcfc
def w94 : Nat := 0xaaaaaa00aaaaaa00
def w95 : Nat := 0xaaaaaa00aaaaaa
def w96 : Nat := 0xaaaaa8a8aaaaa8a8
def w97 : Nat := 0xb0b0b0b0b0b0b0b0
def w98 : Nat := 0xfc00fc00fc00fc00
def w99 : Nat := 0xffccffccffccffcc
def w100 : Nat := 0x5500550055005500
def w101 : Nat := 0xeeeeeeeeaaaaaaaa
def w102 : Nat := 0xf0fcf0fcf0fcf0fc
def w103 : Nat := 0xcccc0000cccc
def w104 : Nat := 0x5f005f005f005f00
def w105 : Nat := 0xfcccfcccfcccfccc
def w106 : Nat := 0xffff00ccffff00cc
def w107 : Nat := 0xffff2222ffff2222
def w108 : Nat := 0xffe0ffe0ffe0ffe0
def w109 : Nat := 0xf0f03030f0f0f0f0
def w110 : Nat := 0x30f030f030f030f0
def w111 : Nat := 0xf300f300f300f300
def w112 : Nat := 0xcccc00cccccc00cc
def w113 : Nat := 0xcf00cf00cf00cf00
def w114 : Nat := 0xcc0ccc0ccc0ccc0c
def w115 : Nat := 0xf0f0f000f0f0f00
def w116 : Nat := 0x8888880088888800
def w117 : Nat := 0xff33ff00ff33ff00
def w118 : Nat := 0xff330000ff330000
def w119 : Nat := 0xa2a2a2a2a2a2a2a2
def w120 : Nat := 0xaaaa2222aaaa2222
def w121 : Nat := 0xfffff3f3fffff3f3
def w122 : Nat := 0xbbbbbbbbffffffff
def w123 : Nat := 0x3737373737373737
def w124 : Nat := 0xffffe0e0ffffe0e0
def w125 : Nat := 0x13131313ffffffff
def w126 : Nat := 0xffff3030fffff0f0
def w127 : Nat := 0x37373737ffffffff
def w128 : Nat := 0xf2f2f2f2f2f2f2f2
def w129 : Nat := 0x3030f0303030f030
def w130 : Nat := 0x8888aaaa8888aaaa
def w131 : Nat := 0xf0f0f000f0f0f0
def w132 : Nat := 0xb3b3b3b3b3b3b3b3
def w133 : Nat := 0xffc0ffc0ff00ff00
def w134 : Nat := 0xffffc0c0ffff0000
def w135 : Nat := 0xfffffcfc00000000
def w136 : Nat := 0x5050505050505050
def w137 : Nat := 0xaaa0aaa0aaa0aaa0
def w138 : Nat := 0xaa00aa00aa00aa
def w139 : Nat := 0xf0000000f000
def w140 : Nat := 0xffff0f00ffff0f00
def w141 : Nat := 0xcccc0c0ccccc0c0c
def w142 : Nat := 0x33ff000033ff0000
def w143 : Nat := 0xf00ff000f00ff00
def w144 : Nat := 0xfff0ff00fff0ff00
def w145 : Nat := 0x2020202020202020
def w146 : Nat := 0x30300000303
def w147 : Nat := 0xa0a0a0a0a0a0a0a
def w148 : Nat := 0xccc0ccc0ccc0ccc0
def w149 : Nat := 0xfaaafaaafaaafaaa
def w150 : Nat := 0x33ff22aa33ff22aa
def w151 : Nat := 0x3330333033303330
def w152 : Nat := 0xffffcc00ffffcc00
def w153 : Nat := 0xffff00f0ffff00f0
def w154 : Nat := 0xff0f0000ff0f0000
def w155 : Nat := 0xcfcf0000cfcf0000
def w156 : Nat := 0x3300ff003300ff00
def w157 : Nat := 0xffccff00ffccff00
def w158 : Nat := 0xffffccccffff0000
def w159 : Nat := 0x8080808000000000
def w160 : Nat := 0xccccc8c8ccccc8c8
def w161 : Nat := 0xf0f0c0c0f0f00000
def w162 : Nat := 0xfffffafa00000000
def w163 : Nat := 0xe2e2e2e2e2e2e2e2
def w164 : Nat := 0xccccc8c800000000
def w165 : Nat := 0xccccffccccccffcc
def w166 : Nat := 0xccf0fc00ccf0fc
def w167 : Nat := 0xff00fff0ff00fff0
def w168 : Nat := 0xff30ff30ff30ff30
def w169 : Nat := 0xfffff000fffff000
def w170 : Nat := 0x88aaaa0088aaaa
def w171 : Nat := 0xcc444444cc444444
def w172 : Nat := 0xffccccccffcccccc
def w173 : Nat := 0xcccccc00cccccc
def w174 : Nat := 0x88aa88aa88aa88aa
def w175 : Nat := 0xfff0ffa0fff0ffa0
def w176 : Nat := 0xffffffa0ffffffa0
def w177 : Nat := 0x303ffffffff
def w178 : Nat := 0xffffff30ffffff30
def w179 : Nat := 0xa2a2a2a2aaaaaaaa
def w180 : Nat := 0xd0d0d0d0d0d0d0d0
def w181 : Nat := 0x50f050f050f050f0
def w182 : Nat := 0xcfcf8a8acfcf8a8a
def w183 : Nat := 0xff00ff00ff00ff0
def w184 : Nat := 0xeeaaeeaaeeaaeeaa
def w185 : Nat := 0xff003300ff003300
def w186 : Nat := 0x88888800888888
def w187 : Nat := 0xffff0000ffff00
def w188 : Nat := 0xccffcc00ccffcc
def w189 : Nat := 0xf0fff000f0fff00
def w190 : Nat := 0x3333cccc3333cccc
def w191 : Nat := 0x888888aa888888aa
def w192 : Nat := 0xf0000000f0000000
def w193 : Nat := 0xaa88aa88aa88aa88
def w194 : Nat := 0xc0ccccc0c0ccccc
def w195 : Nat := 0xcc00ff00cc00ff00
def w196 : Nat := 0xffaa0000ffaa0000
def w197 : Nat := 0xc0f0c0f0c0f0c0f0
def w198 : Nat := 0xcccc8888cccc8888
def w199 : Nat := 0xf8f8f8f8f8f8f8f8
def w200 : Nat := 0xf0f0f3f3f0f0f3f3
def w201 : Nat := 0x30303030f0f0f0f
def w202 : Nat := 0x707070707070707
def w203 : Nat := 0x22222222aaaaaaaa
def w204 : Nat := 0x30303030f0f0f0f0
def w205 : Nat := 0xc0c08080c0c08080
def w206 : Nat := 0xcccc8080cccc8080
def w207 : Nat := 0xffccffc0ffccffc0
def w208 : Nat := 0xfffffcfcfffff0f0
def w209 : Nat := 0xe0e0e0e000000000
def w210 : Nat := 0xf0f0c0c000000000
def w211 : Nat := 0xf8f8f8f800000000
def w212 : Nat := 0x7070707ffffffff
def w213 : Nat := 0xbbbbbb00bbbbbb00
def w214 : Nat := 0xf0f02020f0f02020
def w215 : Nat := 0xb3b3b3b3ffffffff
def w216 : Nat := 0xaaaa2222aaaaaaaa
def w217 : Nat := 0xb0b0b0b0f0f0f0f0
def w218 : Nat := 0xffff2222ffffaaaa
def w219 : Nat := 0xfffff3f3ffffffff
def w220 : Nat := 0xaaaaa8a8aaaaa0a0
def w221 : Nat := 0xfcfc0000fcfc
def w222 : Nat := 0xffff0c0cffff0c0c
def w223 : Nat := 0xc000c000c000c000
def w224 : Nat := 0xfc00fc00fc00fc
def w225 : Nat := 0xffcc0000ffcc
def w226 : Nat := 0x33cc33cc33cc33cc
def w227 : Nat := 0xcfcfcf00cfcfcf00
def w228 : Nat := 0xf0000000f0
def w229 : Nat := 0xff00ffccff00ffcc
def w230 : Nat := 0x7777770077777700
def w231 : Nat := 0xf0000000f00000
def w232 : Nat := 0x88008800880088
def w233 : Nat := 0x8800880088008800
def w234 : Nat := 0xfcfcf0f0fcfcf0f0
def w235 : Nat := 0xaaaa8888aaaa8888
def w236 : Nat := 0xffcc0000ffcc0000
def w237 : Nat := 0x3030000030300000
def w238 : Nat := 0xdcdcdcdcdcdcdcdc
def w239 : Nat := 0x7575000075750000
def w240 : Nat := 0xcfcfcfcfcfcfcfcf
def w241 : Nat := 0xabababababababab
def w242 : Nat := 0x3333303033333030
def w243 : Nat := 0x8888808088888080
def w244 : Nat := 0xeeeeececeeeeecec
def w245 : Nat := 0xffff0303ffffffff
def w246 : Nat := 0xffb0ffb0ffb0ffb0
def w247 : Nat := 0xbbb0bbb0bbb0bbb0
def w248 : Nat := 0xfff0ff30fff0ff30
def w249 : Nat := 0xc0c0c0c0cccccccc
def w250 : Nat := 0xf2f2f2f2fafafafa
def w251 : Nat := 0xffe0ffe0ffa0ffa0
def w252 : Nat := 0xeeeee0e0aaaaa0a0
def w253 : Nat := 0xffffe0e0ffffa0a0
def w254 : Nat := 0x2a2a2a2a2a2a2a2a
def w255 : Nat := 0x3232323232323232
def w256 : Nat := 0xf050f050f050f050
def w257 : Nat := 0xf500f500f500f500
def w258 : Nat := 0xfcfc0cfcfcfc0cfc
def w259 : Nat := 0x3ff02aa03ff02aa
def w260 : Nat := 0xfff0aaa0fff0aaa
def w261 : Nat := 0xccff88aaccff88aa
def w262 : Nat := 0xf0ffa0aaf0ffa0aa
def w263 : Nat := 0xfcfcf0fcfcfcf0fc
def w264 : Nat := 0xc0cff0c0c0cff0c
def w265 : Nat := 0xffff0cccffff0ccc
def w266 : Nat := 0x3300f3003300f300
def w267 : Nat := 0xf330f330f330f330
def w268 : Nat := 0xfcfc00fcfcfc00fc
def w269 : Nat := 0xff000c00ff000c00
def w270 : Nat := 0xf0f0fff0f0f0fff0
def w271 : Nat := 0xfff00000fff0
def w272 : Nat := 0x3030ff303030ff30
def w273 : Nat := 0xf0f0f030f0f0f030
def w274 : Nat := 0xcf8acf8acf8acf8a
def w275 : Nat := 0xcc000000cc
def w276 : Nat := 0xc0c00000c0c0
def w277 : Nat := 0xcc000000cc00
def w278 : Nat := 0xc000c000c000c0
def w279 : Nat := 0xff00cc00ff00cc
def w280 : Nat := 0xff00cc00ff00cc00
def w281 : Nat := 0xffff3300ffff3300
def w282 : Nat := 0xaaa0aaa0aaa0aaa
def w283 : Nat := 0x77ff000077ff0000
def w284 : Nat := 0xf0f0c000f0f0c000
def w285 : Nat := 0xcc000000cc0000
def w286 : Nat := 0xfff00000fff0000
def w287 : Nat := 0xf000f0f0f000f0f0
def w288 : Nat := 0xfcf00000fcf0000
def w289 : Nat := 0x33f3000033f30000
def w290 : Nat := 0xf030f000f030f000
def w291 : Nat := 0xff300000ff300000
def w292 : Nat := 0xaaf0aaf0aaf0aaf0
def w293 : Nat := 0xaa0aaa0aaa0aaa0a
def w294 : Nat := 0xf0ff0000f0ff0000
def w295 : Nat := 0xf5f50000f5f50000
def w296 : Nat := 0xfff00000fff00000
def w297 : Nat := 0x5050000050500000
def w298 : Nat := 0x3322332233223322
def w299 : Nat := 0xddccddccddccddcc
def w300 : Nat := 0xfa00fa00fa00fa00
def w301 : Nat := 0xffff8888ffff8888
def w302 : Nat := 0x33330000ffff
def w303 : Nat := 0xffff0303ffff0303
def w304 : Nat := 0xeeeeeaeaeeeeeaea
def w305 : Nat := 0xf0f08080f0f08080
def w306 : Nat := 0xf0f0f3f3ffffffff
def w307 : Nat := 0x33003f0033003f
def w308 : Nat := 0xbbbbb0b0bbbbb0b0
def w309 : Nat := 0xfafaf2f2fafaf2f2
def w310 : Nat := 0xffffa2a2ffffa2a2
def w311 : Nat := 0xffffb0b0ffffb0b0
def w312 : Nat := 0xfffff2f2fffff2f2
def w313 : Nat := 0x3333373733333737
def w314 : Nat := 0xffeeffe0ffeeffe0
def w315 : Nat := 0xeeeeecec00000000
def w316 : Nat := 0xfbfbfbf0fbfbfbf0
def w317 : Nat := 0xffffbbb0ffffbbb0
def w318 : Nat := 0xbbbbbb00ffffff00
def w319 : Nat := 0xf0f02020f0f0a0a0
def w320 : Nat := 0xffffff30fffffff0
def w321 : Nat := 0x33333737ffffffff

def Zcl : Nat := 1736164148113840152
def Zjb : List Nat := [0,1,2]
def Zup : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
lemma Zdp : Zu Zcl Zjb Zup = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zuq : List ZD := []
lemma Zqd : ∀ p ∈ Zuq, Zc true Zjb Zcl p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZyI : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zkj : ZJ := (ZyI.map (ZM true Zuq),[],[[]],[3,4],[0,1,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxj : ZG true Zjb Zcl Zkj := ZA (Zt Zqd (by decide +kernel)) (by decide +kernel)
def Zxk : List Nat := [8,16]
def Zxl : List Nat := [1,2,4,32,64,128]
def Zur := Zd Zkj.cuts
def Zus := Zd (Zkj.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zjc : ZH true Zjb Zcl Zup Zkj 0 0 63 2 6 64 65 4095 Zxk Zxl Zur Zus := Zv Zdp Zxj (by decide +kernel)
set_option maxRecDepth 16384 in
def Zoc : List (List Nat) := [[0,1,2,11,10,8,5,3,9,4,7,6,12,13,14]]
set_option maxRecDepth 16384 in
def Zjd : List (List Nat) := [[w147,w136,w3],[w70,w19,w2],[w14,w28,w0],[w254,w3,w0],[w255,w2,w0],[0x4c4c4c4c4c4c4c4c,w2,w0],[0x5454545454545454,w3,w0],[w35,w3,w0],[w2,w97,w3],[w2,w72,w0],[w2,w3,w180],[w2,w3,w128],[w2,w3,0xf4f4f4f4f4f4f4f4],[w2,w37,w0],[w3,w17,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zut : Zp true Zcl 2 Zjd := Zf (nl := 0) (nx := []) (Zb Zoc 0 []) Zjc (Zr true Zcl 1) rfl rfl (by decide +kernel)
def Zuu := Zd Zjd
set_option maxRecDepth 16384 in
lemma Zuv : 15 = Zjd.length := rfl
set_option maxRecDepth 16384 in
def Zje : List (List Nat) := [[w147,w2,w3,w0],[w70,w2,w3,w0],[w42,w2,w3,w0],[w19,w2,w3,w0],[0x4444444444444444,w2,w3,w0],[w136,w2,w3,w0],[w14,w2,w3,w0],[w12,w2,w3,w0],[w2,w10,w3,w0],[w2,w3,w28,w0],[w2,w3,w0,w26],[w2,w3,w0,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuw : Zp true Zcl 3 Zje := Zf (nl := 15) (nx := Zuu) (Zb Zoc 18 [0x73b62b2051b14310,764290]) Zjc Zut Zuv rfl (by decide +kernel)
def Zux := Zd Zje
set_option maxRecDepth 16384 in
lemma Zuy : 12 = Zje.length := rfl
set_option maxRecDepth 16384 in
def Zjf : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuz : Zp true Zcl 4 Zjf := Zf (nl := 12) (nx := Zux) (Zb Zoc 12 [0x7135604a9280b]) Zjc Zuw Zuy rfl (by decide +kernel)
def ZzR := Zd Zjf
set_option maxRecDepth 16384 in
lemma ZzS : 1 = Zjf.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zjg : ZP true Zjb Zcl 5 := Zs Zdp Zuz (by decide +kernel)

def ZcH : Nat := 12462776235714718964
def Zgb : List Nat := [0,1,2,3]
def ZuA : List (Nat × Nat × Nat) := [(0,2,3),(1,0,2),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
lemma Zgc : Zu ZcH Zgb ZuA = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZuB : Zc true Zgb ZcH (52428,5,[2,3,0],true) := Zi (w := 2) Zgc Zdp Zjg (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zod : List ZD := [(52428,5,[2,3,0],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqe : ∀ p ∈ Zod, Zc true Zgb ZcH p := by
  intro p hp
  simp only [Zod, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZuB
set_option maxRecDepth 16384 in
def ZyJ : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zkk : ZJ := (ZyJ.map (ZM true Zod),[],[[]],[2,4,5,6,7,10,11,13,15],[0,1,3,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxm : ZG true Zgb ZcH Zkk := ZA (Zt Zqe (by decide +kernel)) (by decide +kernel)
def Zxn : List Nat := [4,16,32,64,128,1024,2048,8192,32768]
def Zxo : List Nat := [1,2,8,256,512,4096,16384]
def ZuC := Zd Zkk.cuts
def ZuD := Zd (Zkk.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuE : ZH true Zgb ZcH ZuA Zkk 1 1 127 9 7 128 72624976668147841 9223372036854775807 Zxn Zxo ZuC ZuD := Zv Zgc Zxm (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyK : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zjh : List (List Nat) := [[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuF : Zp true ZcH 5 Zjh := Zf (nl := 0) (nx := []) (Zb ZyK 2 [36832]) ZuE (Zr true ZcH 4) rfl rfl (by decide +kernel)
def ZzT := Zd Zjh
set_option maxRecDepth 16384 in
lemma ZzU : 1 = Zjh.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zoe : ZP true Zgb ZcH 6 := Zs Zgc ZuF (by decide +kernel)

def ZcI : Nat := 10002647400676625104
def Zgd : List Nat := [0,1,2,3]
def ZuG : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
lemma Zji : Zu ZcI Zgd ZuG = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZuH : Zc true Zgd ZcI (13107,5,[0,3,2],false) := Zi (w := 0) Zji Zdp Zjg (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zof : List ZD := [(13107,5,[0,3,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqf : ∀ p ∈ Zof, Zc true Zgd ZcI p := by
  intro p hp
  simp only [Zof, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZuH
set_option maxRecDepth 16384 in
def ZyL : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zkl : ZJ := (ZyL.map (ZM true Zof),[],[[]],[4,6,7,9,11,15],[0,1,2,3,5,8,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxp : ZG true Zgd ZcI Zkl := ZA (Zt Zqf (by decide +kernel)) (by decide +kernel)
def Zxq : List Nat := [16,64,128,512,2048,32768]
def Zxr : List Nat := [1,2,4,8,32,256,1024,4096,8192,16384]
def ZuI := Zd Zkl.cuts
def ZuJ := Zd (Zkl.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuK : ZH true Zgd ZcI ZuG Zkl 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 Zxq Zxr ZuI ZuJ := Zv Zji Zxp (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyM : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zjj : List (List Nat) := [[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuL : Zp true ZcI 5 Zjj := Zf (nl := 0) (nx := []) (Zb ZyM 2 [45024]) ZuK (Zr true ZcI 4) rfl rfl (by decide +kernel)
def ZzV := Zd Zjj
set_option maxRecDepth 16384 in
lemma ZzW : 1 = Zjj.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuM : ZP true Zgd ZcI 6 := Zs Zji ZuL (by decide +kernel)

def Zdq : Nat := 7378697629483820646
def Zjk : List Nat := [0,1]
def ZuN : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
lemma ZcJ : Zu Zdq Zjk ZuN = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZuO : List ZD := []
lemma Zqg : ∀ p ∈ ZuO, Zc true Zjk Zdq p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZyN : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zkm : ZJ := (ZyN.map (ZM true ZuO),[],[[]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxs : ZG true Zjk Zdq Zkm := ZA (Zt Zqg (by decide +kernel)) (by decide +kernel)
def Zxt : List Nat := [2,4]
def Zxu : List Nat := [1,8]
def ZuP := Zd Zkm.cuts
def ZuQ := Zd (Zkm.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuR : ZH true Zjk Zdq ZuN Zkm 0 0 3 2 2 4 5 15 Zxt Zxu ZuP ZuQ := Zv ZcJ Zxs (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyO : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zjl : List (List Nat) := [[w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuS : Zp true Zdq 2 Zjl := Zf (nl := 0) (nx := []) (Zb ZyO 0 []) ZuR (Zr true Zdq 1) rfl rfl (by decide +kernel)
def ZzX := Zd Zjl
set_option maxRecDepth 16384 in
lemma ZzY : 1 = Zjl.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zge : ZP true Zjk Zdq 3 := Zs ZcJ ZuS (by decide +kernel)

def ZcK : Nat := 3182967604875373612
def Zgf : List Nat := [0,1,2]
def ZuT : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
lemma ZbH : Zu ZcK Zgf ZuT = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZuU : Zc true Zgf ZcK (170,3,[1,2],false) := Zi (w := 1) ZbH ZcJ Zge (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zog : List ZD := [(170,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqh : ∀ p ∈ Zog, Zc true Zgf ZcK p := by
  intro p hp
  simp only [Zog, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZuU
set_option maxRecDepth 16384 in
def ZyP : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zkn : ZJ := (ZyP.map (ZM true Zog),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxv : ZG true Zgf ZcK Zkn := ZA (Zt Zqh (by decide +kernel)) (by decide +kernel)
def Zxw : List Nat := [4,8,32]
def Zxx : List Nat := [1,2,16,64,128]
def ZuV := Zd Zkn.cuts
def ZuW := Zd (Zkn.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuX : ZH true Zgf ZcK ZuT Zkn 1 1 31 3 5 32 1057 32767 Zxw Zxx ZuV ZuW := Zv ZbH Zxv (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyQ : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zjm : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuY : Zp true ZcK 3 Zjm := Zf (nl := 0) (nx := []) (Zb ZyQ 2 [480]) ZuX (Zr true ZcK 2) rfl rfl (by decide +kernel)
def ZzZ := Zd Zjm
set_option maxRecDepth 16384 in
lemma ZAa : 1 = Zjm.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZcL : ZP true Zgf ZcK 4 := Zs ZbH ZuY (by decide +kernel)

def Zdr : Nat := 12442509728149187756
def Zjn : List Nat := [0,1,2]
def ZuZ : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
lemma ZaR : Zu Zdr Zjn ZuZ = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zva : List ZD := []
lemma Zqi : ∀ p ∈ Zva, Zc true Zjn Zdr p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZyR : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zko : ZJ := (ZyR.map (ZM true Zva),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxy : ZG true Zjn Zdr Zko := ZA (Zt Zqi (by decide +kernel)) (by decide +kernel)
def Zxz : List Nat := [4,8,32,128]
def ZxA : List Nat := [1,2,16,64]
def Zvb := Zd Zko.cuts
def Zvc := Zd (Zko.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvd : ZH true Zjn Zdr ZuZ Zko 0 0 15 4 4 16 4369 65535 Zxz ZxA Zvb Zvc := Zv ZaR Zxy (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyS : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zjo : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zve : Zp true Zdr 2 Zjo := Zf (nl := 0) (nx := []) (Zb ZyS 0 []) Zvd (Zr true Zdr 1) rfl rfl (by decide +kernel)
def ZAb := Zd Zjo
set_option maxRecDepth 16384 in
lemma ZAc : 1 = Zjo.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zbh : ZP true Zjn Zdr 3 := Zs ZaR Zve (by decide +kernel)

def Zds : Nat := 3327647950551526958
def Zjp : List Nat := [0,1,2]
def Zvf : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
lemma Zaq : Zu Zds Zjp Zvf = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zvg : List ZD := []
lemma Zqj : ∀ p ∈ Zvg, Zc true Zjp Zds p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZyT : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zkp : ZJ := (ZyT.map (ZM true Zvg),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxB : ZG true Zjp Zds Zkp := ZA (Zt Zqj (by decide +kernel)) (by decide +kernel)
def ZxC : List Nat := [2,4,8,32]
def ZxD : List Nat := [1,16,64,128]
def Zvh := Zd Zkp.cuts
def Zvi := Zd (Zkp.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvj : ZH true Zjp Zds Zvf Zkp 0 0 15 4 4 16 4369 65535 ZxC ZxD Zvh Zvi := Zv Zaq ZxB (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyU : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zjq : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvk : Zp true Zds 2 Zjq := Zf (nl := 0) (nx := []) (Zb ZyU 0 []) Zvj (Zr true Zds 1) rfl rfl (by decide +kernel)
def ZAd := Zd Zjq
set_option maxRecDepth 16384 in
lemma ZAe : 1 = Zjq.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zav : ZP true Zjp Zds 3 := Zs Zaq Zvk (by decide +kernel)

def ZaC : Nat := 2004132414813641680
def Zbu : List Nat := [0,1,2,3]
def Zvl : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
lemma ZbI : Zu ZaC Zbu Zvl = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zvm : Zc true Zbu ZaC (52428,4,[0,2,3],false) := Zi (w := 2) ZbI ZbH ZcL (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvn : Zc true Zbu ZaC (43690,4,[1,3,2],false) := Zi (w := 1) ZbI ZbH ZcL (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvo : Zc true Zbu ZaC (65280,3,[2,1,0],true) := Zi (w := 8) ZbI ZaR Zbh (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvp : Zc true Zbu ZaC (61680,3,[3,0,1],true) := Zi (w := 4) ZbI ZaR Zbh (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvq : Zc true Zbu ZaC (34952,3,[2,3],false) := Zi (w := 3) ZbI ZcJ Zge (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvr : Zc true Zbu ZaC (21845,3,[2,3,1],false) := Zi (w := 0) ZbI Zaq Zav (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvs : Zc true Zbu ZaC (13107,3,[3,2,0],false) := Zi (w := 0) ZbI Zaq Zav (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zoh : List ZD := [(52428,4,[0,2,3],false),(43690,4,[1,3,2],false),(65280,3,[2,1,0],true),(61680,3,[3,0,1],true),(34952,3,[2,3],false),(21845,3,[2,3,1],false),(13107,3,[3,2,0],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqk : ∀ p ∈ Zoh, Zc true Zbu ZaC p := by
  intro p hp
  simp only [Zoh, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Zvm
  · exact Zvn
  · exact Zvo
  · exact Zvp
  · exact Zvq
  · exact Zvr
  · exact Zvs
set_option maxRecDepth 16384 in
def ZyV : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
set_option maxRecDepth 16384 in
def Zkq : ZJ := (ZyV.map (ZM true Zoh),[],[[]],[4,6,7,8,9,11,12],[0,1,2,3,5,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxE : ZG true Zbu ZaC Zkq := ZA (Zt Zqk (by decide +kernel)) (by decide +kernel)
def ZxF : List Nat := [16,64,128,256,512,2048,4096]
def ZxG : List Nat := [1,2,4,8,32,1024,8192,16384,32768]
def Zvt := Zd Zkq.cuts
def Zvu := Zd (Zkq.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZdK : ZH true Zbu ZaC Zvl Zkq 7 7 511 7 9 512 18049651735527937 9223372036854775807 ZxF ZxG Zvt Zvu := Zv ZbI ZxE (by decide +kernel)
set_option maxRecDepth 16384 in
def Zkr : List (List Nat) := [[4,2,5,3,6,7,8,1,0,13,9,10,11,12,17,18],[14,16,15,25,20,24,22,27,26,19,21,23]]
set_option maxRecDepth 16384 in
def Zjr : List (List Nat) := [[w34,w104,w2,w3],[w62,w110,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvv : Zp true ZaC 3 Zjr := Zf (nl := 0) (nx := []) (Zb Zkr 0 []) ZdK (Zr true ZaC 2) rfl rfl (by decide +kernel)
def Zvw := Zd Zjr
set_option maxRecDepth 16384 in
lemma Zvx : 2 = Zjr.length := rfl
set_option maxRecDepth 16384 in
def Zjs : List (List Nat) := [[w24,w62,w2,w3,w0],[w34,w147,w2,w3,w4],[w34,w12,w2,w3,w4],[w62,w2,w21,w3,w0],[w12,w2,w3,w4,w7],[w2,w21,w3,w0,w7],[w2,w3,w32,w0,w4],[w254,w3,w0,w4],[w110,w2,w3,w0,w4],[0x3f003f003f003f00,w2,w3,w0,w4],[0x44cc44cc44cc44cc,w2,w0,w4],[w181,w2,w3,w0,w4],[w104,w2,w3,w0,w4],[0xaa22aa22aa22aa22,w3,w0,w4],[w137,w3,w0,w4],[w2,0xc4c4c4c4c4c4c4c4,w0,w4],[w2,w148,w0,w4],[w2,w3,w41,w0,w4],[w2,w3,w256,w0,w4],[w2,w3,w0,w111,w4],[w2,w3,w0,w257,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvy : Zp true ZaC 4 Zjs := Zf (nl := 2) (nx := Zvw) (Zb Zkr 27 [0x220600422006050,0xe0220112250]) ZdK Zvv Zvx rfl (by decide +kernel)
def Zvz := Zd Zjs
set_option maxRecDepth 16384 in
lemma ZvA : 21 = Zjs.length := rfl
set_option maxRecDepth 16384 in
def Zjt : List (List Nat) := [[w138,w2,w3,w0,w4],[w24,w2,w3,w0,w4],[w34,w2,w3,w0,w4],[w147,w2,w3,w0,w4],[w70,w2,w3,w0,w4],[w62,w2,w3,w0,w4],[w12,w2,w3,w0,w4],[w85,w2,w3,w0,w4],[w2,w10,w3,w0,w4],[w2,w21,w3,w0,w4],[w2,w3,w32,w0,w4],[w2,w3,w0,w4,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvB : Zp true ZaC 5 Zjt := Zf (nl := 21) (nx := Zvz) (Zb Zkr 200 [0xe01e18b3310e00e2,0x41e0ab330e49b014,0x191400120015110e,0xb030e01e213116a1,0x6330e200cb110e3b,0xe4db11330e41e0,0x350b90e340032003,0xe0eb1122e00e210e,0x20e01e2a1b00e21,0x220e021e04b3323b,0x11400e40e05b42e0,0xb330e44e00e4006b,0x2020b2b440e04007,0x31b3110e31104040,0xc1412b01011fb12,0x11330e1301011]) ZdK Zvy ZvA rfl (by decide +kernel)
def ZvC := Zd Zjt
set_option maxRecDepth 16384 in
lemma ZvD : 12 = Zjt.length := rfl
set_option maxRecDepth 16384 in
def Zju : List (List Nat) := [[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvE : Zp true ZaC 6 Zju := Zf (nl := 12) (nx := ZvC) (Zb Zkr 22 [0x87b7575b70b791e0,0x2ba4b3b8686b81b]) ZdK ZvB ZvD rfl (by decide +kernel)
def ZAf := Zd Zju
set_option maxRecDepth 16384 in
lemma ZAg : 1 = Zju.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvF : ZP true Zbu ZaC 7 := Zs ZbI ZvE (by decide +kernel)

def ZcM : Nat := 790393795055717112
def Zgg : List Nat := [0,1,2,3]
def ZvG : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
lemma Zjv : Zu ZcM Zgg ZvG = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZvH : Zc true Zgg ZcM (13107,4,[0,2,3],false) := Zi (w := 0) Zjv ZbH ZcL (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zoi : List ZD := [(13107,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zql : ∀ p ∈ Zoi, Zc true Zgg ZcM p := by
  intro p hp
  simp only [Zoi, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZvH
set_option maxRecDepth 16384 in
def ZyW : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zks : ZJ := (ZyW.map (ZM true Zoi),[],[[]],[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxH : ZG true Zgg ZcM Zks := ZA (Zt Zql (by decide +kernel)) (by decide +kernel)
def ZxI : List Nat := [8,16,32,64,128,512,2048]
def ZxJ : List Nat := [1,2,4,256,1024,4096,8192,16384,32768]
def ZvI := Zd Zks.cuts
def ZvJ := Zd (Zks.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvK : ZH true Zgg ZcM ZvG Zks 1 1 511 7 9 512 18049651735527937 9223372036854775807 ZxI ZxJ ZvI ZvJ := Zv Zjv ZxH (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyX : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zjw : List (List Nat) := [[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvL : Zp true ZcM 4 Zjw := Zf (nl := 0) (nx := []) (Zb ZyX 2 [1504]) ZvK (Zr true ZcM 3) rfl rfl (by decide +kernel)
def ZAh := Zd Zjw
set_option maxRecDepth 16384 in
lemma ZAi : 1 = Zjw.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvM : ZP true Zgg ZcM 5 := Zs Zjv ZvL (by decide +kernel)

def ZcN : Nat := 791519712142691068
def Zgh : List Nat := [0,1,2,3]
def ZvN : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
lemma Zkt : Zu ZcN Zgh ZvN = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZvO : Zc true Zgh ZcN (13107,4,[0,2,3],false) := Zi (w := 0) Zkt ZbH ZcL (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zoj : List ZD := [(13107,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqm : ∀ p ∈ Zoj, Zc true Zgh ZcN p := by
  intro p hp
  simp only [Zoj, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZvO
set_option maxRecDepth 16384 in
def ZyY : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zku : ZJ := (ZyY.map (ZM true Zoj),[],[[]],[2,3,4,5,6,7,9,11],[0,1,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxK : ZG true Zgh ZcN Zku := ZA (Zt Zqm (by decide +kernel)) (by decide +kernel)
def ZxL : List Nat := [4,8,16,32,64,128,512,2048]
def ZxM : List Nat := [1,2,256,1024,4096,8192,16384,32768]
def ZvP := Zd Zku.cuts
def ZvQ := Zd (Zku.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvR : ZH true Zgh ZcN ZvN Zku 1 1 255 8 8 256 72340172838076673 18446744073709551615 ZxL ZxM ZvP ZvQ := Zv Zkt ZxK (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyZ : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zjx : List (List Nat) := [[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvS : Zp true ZcN 4 Zjx := Zf (nl := 0) (nx := []) (Zb ZyZ 2 [1504]) ZvR (Zr true ZcN 3) rfl rfl (by decide +kernel)
def ZAj := Zd Zjx
set_option maxRecDepth 16384 in
lemma ZAk : 1 = Zjx.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zza : ZP true Zgh ZcN 5 := Zs Zkt ZvS (by decide +kernel)

def ZbP : Nat := 4485090715960753726
def ZcS : List Nat := [0,1,2]
def Zpo : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
lemma ZdL : Zu ZbP ZcS Zpo = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zqn : Zc true ZcS ZbP (85,3,[1,2],false) := Zi (w := 0) ZdL ZcJ Zge (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zkv : List ZD := [(85,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zok : ∀ p ∈ Zkv, Zc true ZcS ZbP p := by
  intro p hp
  simp only [Zkv, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zqn
set_option maxRecDepth 16384 in
def ZxN : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zic : ZJ := (ZxN.map (ZM true Zkv),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvT : ZG true ZcS ZbP Zic := ZA (Zt Zok (by decide +kernel)) (by decide +kernel)
def ZvU : List Nat := [2,4,8,16,32]
def ZvV : List Nat := [1,64,128]
def Zqo := Zd Zic.cuts
def Zqp := Zd (Zic.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqq : ZH true ZcS ZbP Zpo Zic 1 1 7 5 3 8 4681 32767 ZvU ZvV Zqo Zqp := Zv ZdL ZvT (by decide +kernel)
set_option maxRecDepth 16384 in
def ZxO : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zgi : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqr : Zp true ZbP 3 Zgi := Zf (nl := 0) (nx := []) (Zb ZxO 2 [480]) Zqq (Zr true ZbP 2) rfl rfl (by decide +kernel)
def Zzb := Zd Zgi
set_option maxRecDepth 16384 in
lemma Zzc : 1 = Zgi.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zpp : ZP true ZcS ZbP 4 := Zs ZdL Zqr (by decide +kernel)

def ZQ : Nat := 274705876387885962
def Zab : List Nat := [0,1,2,3,4]
def Zpq : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
lemma Zae : Zu ZQ Zab Zpq = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zqs : Zc true Zab ZQ (65535,6,[2,0,3,1],false) := Zi (w := 0) Zae Zgc Zoe (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqt : Zc true Zab ZQ (2863311530,6,[3,4,2,1],true) := Zi (w := 1) Zae Zji ZuM (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqu : Zc true Zab ZQ (1431655765,7,[1,2,3,4],false) := Zi (w := 0) Zae ZbI ZvF (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqv : Zc true Zab ZQ (4042322160,5,[1,0,3,4],false) := Zi (w := 4) Zae Zjv ZvM (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqw : Zc true Zab ZQ (3435973836,5,[2,0,4,3],false) := Zi (w := 2) Zae Zkt Zza (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqx : Zc true Zab ZQ (3233857728,4,[0,3,4],false) := Zi (w := 6) Zae ZdL Zpp (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqy : Zc true Zab ZQ (1426085120,3,[4,1,2],true) := Zi (w := 8) Zae ZaR Zbh (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqz : Zc true Zab ZQ (2863267840,3,[3,2,1],true) := Zi (w := 17) Zae ZaR Zbh (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZqA : Zc true Zab ZQ (43690,5,[1,3,2],true) := Zi (w := 1) Zae Zdp Zjg (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZqB : Zc true Zab ZQ (1145324612,4,[2,4,3],false) := Zi (w := 2) Zae ZbH ZcL (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zol : Zc true Zab ZQ (1077952576,3,[3,4],false) := Zi (w := 6) Zae ZcJ Zge (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zom : Zc true Zab ZQ (3855,3,[0,3,1],false) := Zi (w := 0) Zae Zaq Zav (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zon : Zc true Zab ZQ (2852170240,3,[4,1,2],true) := Zi (w := 9) Zae ZaR Zbh (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zoo : Zc true Zab ZQ (52428,3,[2,0,3],false) := Zi (w := 2) Zae ZaR Zbh (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zop : Zc true Zab ZQ (286331153,3,[3,4,2],false) := Zi (w := 0) Zae Zaq Zav (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zoq : Zc true Zab ZQ (84215045,3,[4,3,1],false) := Zi (w := 0) Zae Zaq Zav (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zor : Zc true Zab ZQ (1431633920,3,[3,2,1],true) := Zi (w := 16) Zae ZaR Zbh (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zkw : List ZD := [(65535,6,[2,0,3,1],false),(2863311530,6,[3,4,2,1],true),(1431655765,7,[1,2,3,4],false),(4042322160,5,[1,0,3,4],false),(3435973836,5,[2,0,4,3],false),(3233857728,4,[0,3,4],false),(1426085120,3,[4,1,2],true),(2863267840,3,[3,2,1],true),(43690,5,[1,3,2],true),(1145324612,4,[2,4,3],false),(1077952576,3,[3,4],false),(3855,3,[0,3,1],false),(2852170240,3,[4,1,2],true),(52428,3,[2,0,3],false),(286331153,3,[3,4,2],false),(84215045,3,[4,3,1],false),(1431633920,3,[3,2,1],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zos : ∀ p ∈ Zkw, Zc true Zab ZQ p := by
  intro p hp
  simp only [Zkw, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact Zol
  · exact Zom
  · exact Zon
  · exact Zoo
  · exact Zop
  · exact Zoq
  · exact Zor
set_option maxRecDepth 16384 in
def ZxP : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2)]),(0,[(2,1,2)]),(0,[]),(2,[]),(2,[(0,0,1)]),(2,[(1,0,1)]),(2,[(2,0,1)]),(2,[(3,0,1)]),(2,[(0,0,2)]),(2,[(2,0,2)]),(2,[(3,0,2)]),(2,[(0,1,2)]),(2,[(2,1,2)]),(2,[(3,1,2)]),(3,[(1,1,2)]),(4,[(1,1,3)]),(1,[(0,0,2),(2,3,4)]),(2,[(0,0,1),(2,2,4)]),(5,[(1,0,1)]),(6,[]),(1,[(0,2,3)]),(7,[]),(5,[(2,0,1)]),(8,[(0,0,2)]),(1,[(1,2,3)]),(8,[(1,0,2)]),(1,[(1,2,3),(0,0,4)]),(8,[(1,0,2),(0,1,3)]),(8,[(1,0,2),(3,1,3)]),(8,[(2,0,2)]),(1,[(2,2,3)]),(8,[(3,0,2)]),(9,[]),(8,[(0,0,1)]),(8,[(1,0,1)]),(8,[(2,0,1),(1,2,3)]),(10,[]),(8,[(2,0,1),(2,2,3)]),(8,[(2,0,1)]),(1,[(2,0,3)]),(8,[(3,0,1)]),(8,[]),(1,[(0,0,2),(1,3,4)]),(8,[(0,1,2),(1,0,3)]),(8,[(0,1,2),(2,0,3)]),(1,[(0,0,2)]),(8,[(0,1,2)]),(8,[(1,1,2),(0,0,3)]),(8,[(1,1,2),(3,0,3)]),(8,[(1,1,2)]),(8,[(3,1,2)]),(8,[(2,1,2)]),(11,[]),(12,[]),(13,[]),(2,[(0,0,2),(2,2,3)]),(2,[(2,0,2),(2,2,3)]),(2,[(0,1,2),(2,3,4)]),(2,[(2,1,3),(3,2,3)]),(14,[]),(15,[]),(2,[(2,2,3)]),(2,[(3,2,3)]),(2,[(0,1,2),(2,0,4)]),(2,[(2,0,2),(2,1,4)]),(8,[(3,0,2),(2,0,2)]),(16,[]),(2,[(0,0,2),(1,2,3)]),(8,[(0,0,1),(1,0,1)]),(2,[(2,0,3),(2,2,4)]),(2,[(2,0,3)]),(2,[(2,1,3),(2,2,4)]),(2,[(2,1,3)]),(2,[(1,2,3)])]
set_option maxRecDepth 16384 in
def Zid : ZJ := (ZxP.map (ZM true Zkw),[],[[]],[1,3,7,8,9,12,13,14,15,16,17,18,19,22,23,24,25],[0,2,4,5,6,10,11,20,21,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvW : ZG true Zab ZQ Zid := ZA (Zt Zos (by decide +kernel)) (by decide +kernel)
def ZvX : List Nat := [2,8,128,256,512,4096,8192,16384,32768,65536,131072,262144,524288,4194304,8388608,16777216,33554432]
def ZvY : List Nat := [1,4,16,32,64,1024,2048,1048576,2097152,67108864,134217728,268435456,536870912,1073741824,2147483648]
def ZqC := Zd Zid.cuts
def ZqD := Zd (Zid.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZbC : ZH true Zab ZQ Zpq Zid 74 74 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) ZvX ZvY ZqC ZqD := Zv Zae ZvW (by decide +kernel)
set_option maxRecDepth 16384 in
def ZcT : List (List Nat) := [[36,52,19,21,41,53,59,33,2,51,38,18,54,66,46,29],[25,50,40,31,49,8,11,60,9,12,63,64,3,34,23,14],[74,75,1,76,77,78,80,79,81,15,82,83,61,16,84,85],[92,86,93,87,88,89,90,22,91,30,32,96,111,94,114,95],[100,107,110,97,103,98,102,101,55,105,99,104,108,112,113,115],[116,106,109,13,7,10,73,129,130,117,127,126,125,124,122,123],[119,118,120,128,121,142,137,146,144,145,134,132,133,135,45,136],[131,143,138,139,140,148,141,147,149,27,39,153,152,151,150,20],[67,62,71,72,0,58,157,44,154,158,159,156,37,155,35,57],[69,70,56,42,28,47,183,185,201,203,168,181,189,195,217,169],[194,190,205,214,215,216,182,207,208,218,219,160,161,186,196,184],[211,212,162,163,206,173,213,204,170,191,198,199,164,188,165,175],[177,179,176,180,166,167,209,192,210,193,197,202,174,178,171,172],[187,200,26,43,223,229,230,225,226,6,227,224,228,4,231,233],[234,220,222,5,221,232,17,68,65,48,259,264,257,238,256,243],[250,261,237,260,270,255,258,267,268,265,252,245,247,262,253,254],[248,24,236,235,240,239,242,241,244,249,251]]
set_option maxRecDepth 16384 in
def Zgj : List (List Nat) := [[w36,w2,w86,w9],[w36,w86,w4,w18],[w15,w0,w86,w18],[w32,w86,w33,w1],[w15,w129,w21,w18],[w15,w21,w182,w0],[w3,w258,w4,w18],[w41,w98,w33,w1],[w15,w259,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqE : Zp true ZQ 3 Zgj := Zf (nl := 0) (nx := []) (Zb ZcT 0 []) ZbC (Zr true ZQ 2) rfl rfl (by decide +kernel)
def ZqF := Zd Zgj
set_option maxRecDepth 16384 in
lemma ZqG : 9 = Zgj.length := rfl
set_option maxRecDepth 16384 in
def Zgk : List (List Nat) := [[w139,w3,w16,w4,w18],[w139,w51,w3,w0,w4],[w36,w24,w2,w16,w9],[w36,w24,w16,w4,w18],[w36,w19,w2,w21,w9],[w36,w19,w21,w4,w18],[w15,w24,w70,w0,w18],[w15,w24,w0,w16,w18],[w15,w19,w21,w0,w18],[w15,w2,w21,w41,w1],[w15,w10,w21,w0,w18],[w24,w32,w16,w33,w1],[w24,w0,w98,w33,w1],[w52,w149,w16,w4,w1],[w52,w16,w4,w33,w1],[w52,w16,w4,w1,w18],[w19,w21,w32,w33,w1],[w2,w41,w111,w4,w1],[w2,w41,w86,w4,w1],[w41,w16,w4,w33,w1],[w36,w51,w19,w3,w4],[w36,w51,w3,w16,w4],[w36,w2,w86,w4,w1],[w15,w51,w62,w3,w0],[w15,w51,w66,w3,w0],[w15,w52,w0,w4,w18],[w15,w2,w0,w86,w1],[w15,w21,w112,w0,w18],[w15,w21,w165,w0,w18],[w15,w3,w113,w0,w18],[w15,w3,w0,w98,w18],[w15,w0,w105,w4,w18],[w51,w3,w0,w4,w140],[w70,w3,w90,w4,w18],[w70,w41,w4,w33,w1],[w52,w41,w4,w33,w1],[w62,w3,w90,w4,w18],[w19,w3,w91,w4,w18],[w2,w32,w86,w4,w1],[w2,w0,w86,w1,w9],[w3,w16,w91,w4,w18],[w0,w86,w4,w33,w1],[w0,w86,w4,w1,w18],[w36,w150,w3,w0,w4],[w221,w51,w3,w0,w4],[w15,w260,w3,w0,w4],[w15,w129,w2,w21,w1],[w15,w129,w3,w4,w18],[w15,w150,w21,w3,w0],[w15,w150,w3,w0],[w15,w150,w3,w0,w4],[w15,w3,w261,w0,w4],[w15,w3,w182,w0,w4],[w15,w3,w0,w262,w4],[w15,w3,w263,w4,w18],[w166,w2,w3,w0,w9],[w166,w3,w0,w4,w18],[w51,w52,w0,w4,w1],[w51,w3,w90,w0,w4],[w51,w3,w0,w111,w1],[w51,w3,w0,w91,w4],[w51,w3,w0,w4,w222],[w51,w0,w105,w4,w1],[w264,w3,w0,w4,w18],[w52,w183,w2,w4,w1],[w52,w0,w4,w265,w18],[w19,w266,w2,w4,w1],[w129,w66,w2,w4,w1],[w2,w3,w258,w4,w1],[w2,w32,w267,w4,w1],[w2,w41,w98,w4,w1],[w21,w182,w0,w4,w1],[w3,w0,w268,w4,w18],[w3,w0,w269,w4,w18],[w184,w0,w86,w4,w1],[w51,0xfff0fa00fff0fa,w3,w0,w4],[w51,0xccc0c8c0ccc0c8c,w0,w4,w1],[w51,w0,0xfcccfcdcfcccfcdc,w4,w1],[0xffa0aa00ffa0aa,w3,w0,w91,w4],[w259,w3,w0,w4,w1],[0xcc00cc00cc00cc0,w183,w2,w4,w1],[0xcff08aa0cff08aa,w3,w0,w4,w1],[0x30ff20aa30ff20aa,w3,w0,w4,w1],[0x30ff30ba30ff30ba,w3,w0,w4,w1],[w2,w41,w267,w4,w1],[w0,w86,0xfebafebafebafeba,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqH : Zp true ZQ 4 Zgk := Zf (nl := 9) (nx := ZqF) (Zb ZcT 51 [0xc8c8c6c5c6c5c9bc,0x775c6cdc9cdc9c5c,0x5c9cbc00fcac8c01,0xcc77ac6ac78c6c9c,0xc206ccdcbc0070e0,47]) ZbC ZqE ZqG rfl (by decide +kernel)
def ZqI := Zd Zgk
set_option maxRecDepth 16384 in
lemma ZqJ : 86 = Zgk.length := rfl
set_option maxRecDepth 16384 in
def Zgl : List (List Nat) := [[w15,w24,w2,w21,w0,w1],[w15,w2,w21,w3,w0,w9],[w139,w2,w3,w16,w4,w1],[w139,w3,w0,w4,w18],[w223,w3,w0,w4,w33,w1],[w36,w24,w2,w3,w0,w9],[w36,w24,w2,w16,w4,w1],[w36,w24,w3,w0,w4,w18],[w36,w19,w2,w21,w4,w1],[w36,w19,w2,w3,w4,w9],[w36,w19,w3,w4,w18],[w36,w2,w21,w3,w0,w9],[w36,w2,w3,w16,w4,w9],[w36,w21,w3,w0,w4,w18],[w36,w3,w16,w4,w18],[w15,w24,w70,w2,w0,w1],[w15,w24,w2,w0,w16,w1],[w15,w24,w3,w0,w18],[w15,w70,w3,w0,w4,w18],[w15,w62,w3,w0,w4,w18],[w15,w19,w2,w21,w0,w1],[w15,w19,w3,w0,w4,w18],[w15,w66,w3,w0,w4,w18],[w15,w2,w10,w21,w0,w1],[w15,w10,w3,w0,w4,w18],[w15,w21,w3,w0,w4,w18],[w15,w21,w3,w0,w18],[w15,w3,w32,w0,w4,w18],[w15,w3,w0,w16,w4,w18],[w24,w70,w2,w0,w1,w9],[w24,w70,w0,w4,w33,w1],[w24,w70,w0,w4,w1,w18],[w24,w2,w32,w16,w4,w1],[w24,w2,w41,w16,w4,w1],[w24,w2,w0,w98,w4,w1],[w24,w2,w0,w16,w1,w9],[w24,w3,w32,w0,w33,w1],[w24,w0,w16,w4,w33,w1],[w24,w0,w16,w4,w1,w18],[w34,w21,w3,w0,w33,w1],[w52,w2,w32,w16,w4,w1],[w52,w2,w16,w4,w1],[w19,w2,w21,w32,w4,w1],[w19,w2,w21,w0,w1,w9],[w19,w21,w0,w4,w33,w1],[w19,w21,w0,w4,w1,w18],[w19,w3,w32,w4,w33,w1],[w2,w10,w21,w0,w1,w9],[w2,w21,w41,w0,w4,w1],[w2,w21,w41,w4,w1],[w2,w3,w90,w0,w4,w9],[w2,w41,w16,w4,w1],[w10,w21,w0,w4,w33,w1],[w10,w21,w0,w4,w1,w18],[w21,w3,w32,w0,w33,w1],[w3,w32,w16,w4,w33,w1],[w3,w32,w16,w4,w1,w18],[w36,w51,w3,w0,w4],[w36,w141,w3,w0,w4,w18],[w36,w3,w0,w91,w4,w18],[w36,w3,w0,w4,w167,w18],[w221,w3,w0,w4,w18],[w15,w24,w2,w3,w41,w1],[w15,w24,w2,w3,w102,w1],[w15,w224,w2,w3,w0,w1],[w15,w51,w3,w0,w4],[w15,w52,w2,w0,w4,w1],[w15,w151,w2,w0,w4,w1],[w15,w2,w21,w112,w0,w1],[w15,w2,w21,w3,w0,w152],[w15,w2,w21,w165,w0,w1],[w15,w2,w148,w0,w4,w1],[w15,w2,w3,w113,w0,w1],[w15,w2,w3,w41,w4,w1],[w15,w2,w3,w0,w98,w1],[w15,w2,w3,w0,w168,w1],[w15,w2,w3,w102,w4,w1],[w15,w2,w0,w105,w4,w1],[w15,w112,w3,w0,w4,w18],[w15,w3,w165,w0,w4,w18],[w15,w3,w90,w0,w4,w18],[w15,w3,w0,w270,w4,w18],[w225,w3,w0,w4,w18],[w271,w3,w0,w4,w18],[w24,w2,w0,w111,w4,w1],[w224,w3,w0,w33,w1],[w51,w70,w3,w0,w4,w1],[w51,w62,w3,w0,w4,w1],[w51,w19,w3,w0,w4,w1],[w51,w66,w3,w0,w4,w1],[w51,w10,w3,w0,w4,w1],[w51,w21,w3,w0,w4,w1],[w51,w3,w32,w0,w4,w1],[w51,w3,w0,w16,w4,w1],[w70,w2,w3,w90,w4,w1],[w70,w2,w41,w4,w1],[w52,w2,w32,w4,w7,w1],[w52,w2,w41,w4,w1],[w52,w2,w0,w111,w4,w1],[w52,w2,w0,w4,w1,w9],[w52,w3,w0,w149,w4,w1],[w52,w3,w0,w4,w33,w1],[w52,w3,w0,w4,w1,w18],[w52,w32,w0,w4,w33,w1],[w52,w0,w149,w4,w1],[w52,w0,w4,w33,w1],[w52,w0,w4,w1,w18],[w62,w2,w3,w90,w4,w1],[w183,w2,w3,w4,w1],[w19,w2,w141,w4,w1],[w19,w2,w54,w0,w4,w1],[w19,w2,w3,w91,w4,w1],[w19,w21,w184,w0,w4,w1],[w110,w3,w184,w0,w4,w1],[w110,w3,w0,w4,w33,w1],[w66,w2,w112,w0,w4,w1],[w66,w2,w41,w4,w1],[w151,w2,w32,w4,w1],[w151,w0,w4,w33,w1],[w151,w0,w4,w1,w18],[w226,w2,w0,w4,w1],[w2,w112,w0,w16,w4,w1],[w2,w3,w113,w0,w1,w9],[w2,w3,w41,w4,w1,w106],[w2,w3,w48,w16,w4,w1],[w2,w3,w0,w98,w1,w9],[w2,w3,w0,w91,w4,w140],[w2,w3,w0,w91,w4,w9],[w2,w3,w102,w4,w1,w106],[w2,w3,w16,w91,w4,w1],[w2,w3,w16,w4,w1,w169],[w2,w0,w86,w4,w1],[w2,w0,w105,w4,w1,w9],[w114,w3,w0,w4,w33,w1],[w114,w3,w0,w4,w1,w18],[w148,w0,w4,w33,w1],[w148,w0,w4,w1,w18],[w3,w113,w0,w4,w33,w1],[w3,w113,w0,w4,w1,w18],[w3,w32,w149,w16,w4,w1],[w3,w41,w0,w4,w33,w1],[w3,w41,w4,w33,w1],[w3,w41,w4,w1,w18],[w3,w90,w0,w4,w18],[w3,w0,w111,w4,w33,w1],[w3,w0,w111,w4,w1,w18],[w3,w0,w98,w4,w33,w1],[w3,w0,w98,w4,w1,w18],[w3,w0,w98,w33,w1],[w3,w0,w91,w4,w18],[w3,w0,w4,w33,w140],[w3,w0,w4,w106,w18],[w3,w0,w4,w153,w18],[w3,w0,w4,w222,w18],[w3,w0,w4,w140,w18],[w3,w102,w4,w33,w1],[w3,w102,w4,w1,w18],[w32,w0,w105,w4,w33,w1],[w0,w149,w105,w4,w1],[w0,w105,w4,w33,w1],[w0,w105,w4,w1,w18],[w15,w129,w2,w3,w4,w1],[w15,w2,w3,w263,w4,w1],[w24,w2,w0,w86,w4,w1],[w166,w2,w3,w0,w4,w1],[w51,0xcc00cc44cc00cc44,w3,w0,w4,w1],[w51,w3,0xccffcceeccffccee,w0,w4,w1],[w51,w3,0xf000f050f000f050,w0,w4,w1],[w51,w3,w0,0xf0fff0faf0fff0fa,w4,w1],[w264,w2,w3,w0,w4,w1],[w52,w2,w0,w4,w1,w265],[0xcfc0cfc0cfc0cfc,w2,w3,w32,w4,w1],[0xf00cf000f00cf00,w2,w3,w0,w4,w1],[w183,w2,w3,w32,w4,w1],[w260,w3,w0,w4,w1],[w129,w2,w3,w4,w1],[w272,w2,w3,w0,w4,w1],[w266,w2,w3,w0,w4,w1],[w226,w2,w21,w0,w4,w1],[w150,w21,w3,w0,w4,w1],[w150,w3,w0,w4,w1],[w2,w21,w0,w86,w4,w1],[w2,0xcc00fcf0cc00fcf0,w3,w0,w4,w1],[w2,0xcccc0ccccccc0ccc,w0,w4,w1],[w2,w3,w227,w0,w4,w1],[w2,w3,w273,w4,w1],[w2,w3,w0,0xf3f3f300f3f3f300,w4,w1],[w2,w3,w0,w268,w4,w1],[w2,w3,w0,0xfcfcfc00fcfcfc00,w4,w1],[w2,w3,w0,w269,w4,w1],[w2,w3,w0,0xff003f00ff003f00,w4,w1],[w3,w261,w0,w4,w1],[w3,w113,0xefaaefaaefaaefaa,w0,w4,w1],[w3,w274,w0,w4,w1],[w3,w182,w0,w4,w1],[w3,w41,0xfabafabafabafaba,w4,w1],[w3,w0,w262,w4,w1],[w3,w0,w111,0xfbaafbaafbaafbaa,w4,w1],[w3,w0,w98,0xfeaafeaafeaafeaa,w4,w1],[w3,w0,w4,w140,0xffffafaaffffafaa]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqK : Zp true ZQ 5 Zgl := Zf (nl := 86) (nx := ZqI) (Zb ZcT 794 [0xe392e15ca2f6750d,0xfbaf2d6c33115c01,0x3d1f8c9c00f8cc1,0xac8b0accc00f69c1,0x8b0cc8b2e010f2e1,0xe1f3108c5b0ac20f,0xb9c0e030f5c04bcc,0xb1bdc50fbc40f2e5,0x2fbcdc1e57575f51,0x70f3b3bbc060f3b,0xf501fc50f80ff1f5,0xf12f770fc02f390,0x4f7522f303d013da,0x55d0f7c0fb0f94f9,0x177fc3d42f732f77,0x35c52f3f0fe0f00e,0x111f2d501fdc0c2f,0xd0d2f5d4d21f0bc1,0x1f7d4d0b0b8c31f6,0x8ddc9c51f16d4d4,0x1fbd221f0ad09d11,0xe2f51fbdcd41fac3,0x25660e0cdbd2fccc,0x116b0d20e05d250e,0xcd4c0d2f00e107d,0xcad2cd4d9dbd4c3d,0x33f2f6c77a4fd3f5,0xa4f3315b5b20f40f,0x62f2e31b394f94f9,0x1e703f6c0e71e50d,0xf0f1002d80f2a0f2,0xb0fcaf772fc0f505,0xfe3f0d50590f0505,0xe0f085f505501fe3,0xb0f0c0faa92f82f6,0x1e50e01cb6b3aa,0x95f4e20dd24e9b22,0x1f033f4b23f13f20,0xf0720f02b4f80f76,0x753f43f090f3f0a0,0xfa2f62f5b40f06c,0x3f11011f11dd0106,0x1671f11dd0e073f6,0x59d28d102d02ddd1,0xd11fbfb18d00ad83,0xf1adc4fc4f0071f9,0x2df0fc4fc4f1e183,0xe50d4f70f30053f,0xf293f6110daf61e0,0xe4f00b3fa3f0610,0x25063f0e050e2550,0xeaf4e2ecec0e050e,0x100e5001e5005500,0x4f030f51990379f5,0x21f05d051f041f0f,0xe085f50f31f00f00,0xcd001e500a5fa5f2,0x11f7d2d8d90f05f3,0x5f0e02e271f7dcd2,0xe52e1551115f1,0xb70f10e6b0e160f1,0xf25f3311cd2d03f6,0x4f3311cd6decec13,0xfcd6d0e0b79f01f0,0x3991e110f30f0ee3,0x331e0f2f9914f993,0x4b002e50e12e50e1,0xe93e023f33c3f3e,0xf0e24c4c1e061f33,0x100cd2d001e50035,0xf11e089f89f1efd1,0x2f615f0043f85fe0,0xf05d082f035f72f9,0x734f24fcb06c1fd1,0x3083fb2fa4f70a4f,0x1e45f2273f0050e0,0x611615f1e152f1e1,0xf30593f663663b3f,0x2f722f77e1f2e732,0x3660e2b3200a3f4,0x3050c2f0330e511,0x2f7b02e7b3050c3f,0x20e2f1e0331c1c01,0x551102f111e00e12,0xf1f9001e900111e2,0x61f334e93e02d]) ZbC ZqH ZqJ rfl (by decide +kernel)
def ZqL := Zd Zgl
set_option maxRecDepth 16384 in
lemma ZqM : 200 = Zgl.length := rfl
set_option maxRecDepth 16384 in
def Zgm : List (List Nat) := [[w15,w2,w3,w0,w4,w9],[w24,w2,w21,w0,w4,w1],[w34,w2,w3,w32,w4,w1],[w275,w2,w3,w0,w4,w1],[w228,w2,w3,w0,w4,w1],[w276,w2,w3,w0,w4,w1],[w277,w2,w3,w0,w4,w1],[w139,w2,w3,w0,w4,w1],[w278,w2,w3,w0,w4,w1],[w2,w223,w3,w0,w4,w1],[w103,w34,w2,w3,w0,w4,w1],[w103,w2,w3,w32,w0,w4,w1],[w36,w24,w2,w3,w0,w4,w1],[w36,w19,w2,w3,w4,w1],[w36,w2,w21,w3,w0,w4,w1],[w36,w2,w3,w0,w4,w9],[w36,w2,w3,w16,w4,w1],[w36,w3,w0,w4,w18],[w15,w24,w2,w3,w0,w4,w1],[w15,w24,w2,w3,w0,w1],[w15,w34,w2,w3,w0,w4,w1],[w15,w70,w2,w3,w0,w4,w1],[w15,w62,w2,w3,w0,w4,w1],[w15,w19,w2,w3,w0,w4,w1],[w15,w66,w2,w3,w0,w4,w1],[w15,w2,w10,w3,w0,w4,w1],[w15,w2,w21,w3,w0,w4,w1],[w15,w2,w21,w3,w0,w1],[w15,w2,w3,w32,w0,w4,w1],[w15,w2,w3,w0,w16,w4,w1],[w15,w2,w3,w0,w4,w99,w1],[w15,w2,w3,w0,w4,w7,w1],[w15,w3,w0,w4,w18],[w24,w70,w2,w0,w4,w1],[w24,w66,w2,w0,w4,w1],[w24,w2,w3,w32,w0,w4,w1],[w24,w2,w3,w0,w1,w9],[w24,w2,w0,w16,w4,w1],[w24,w3,w0,w4,w33,w1],[w24,w3,w0,w4,w1,w18],[w34,w62,w2,w3,w4,w1],[w34,w2,w21,w3,w0,w4,w1],[w34,w3,w0,w4,w33,w1],[w34,w3,w0,w4,w1,w18],[w70,w2,w3,w0,w4,w1,w9],[w70,w3,w0,w4,w33,w1],[w70,w3,w0,w4,w1,w18],[w62,w2,w3,w0,w4,w1,w9],[w62,w3,w0,w4,w33,w1],[w62,w3,w0,w4,w1,w18],[w19,w2,w21,w0,w4,w1],[w19,w2,w3,w32,w4,w1],[w19,w2,w3,w0,w4,w1,w9],[w19,w3,w0,w4,w33,w1],[w19,w3,w0,w4,w1,w18],[w66,w2,w3,w0,w4,w1,w9],[w66,w3,w0,w4,w33,w1],[w66,w3,w0,w4,w1,w18],[w2,w10,w21,w0,w4,w1],[w2,w10,w3,w0,w4,w1,w9],[w2,w21,w3,w32,w0,w4,w1],[w2,w21,w3,w0,w4,w1,w9],[w2,w21,w3,w0,w1,w9],[w2,w21,w0,w4,w99,w1],[w2,w3,w32,w0,w4,w1,w9],[w2,w3,w32,w16,w4,w1],[w2,w3,w32,w4,w7,w1],[w2,w3,w0,w16,w4,w1,w9],[w10,w3,w0,w4,w33,w1],[w10,w3,w0,w4,w1,w18],[w21,w3,w0,w4,w33,w1],[w21,w3,w0,w4,w1,w18],[w3,w32,w0,w4,w33,w1],[w3,w32,w0,w4,w1,w18],[w3,w0,w16,w4,w33,w1],[w3,w0,w16,w4,w1,w18],[w3,w0,w4,w33,w99,w1],[w3,w0,w4,w33,w7,w1],[w3,w0,w4,w99,w1,w18],[w3,w0,w4,w7,w1,w18],[w36,w2,w141,w3,w0,w4,w1],[w36,w2,w3,w0,w91,w4,w1],[w36,w2,w3,w0,w4,w167,w1],[w221,w2,w3,w0,w4,w1],[w15,w2,w112,w3,w0,w4,w1],[w15,w2,w3,w165,w0,w4,w1],[w15,w2,w3,w90,w0,w4,w1],[w15,w2,w3,w0,w270,w4,w1],[w225,w2,w3,w0,w4,w1],[w271,w2,w3,w0,w4,w1],[w24,w2,w3,w41,w0,w4,w1],[w24,w2,w3,w41,w4,w1],[w24,w2,w3,w0,w4,w1,w106],[w24,w2,w3,w102,w4,w1],[w34,w2,w114,w3,w0,w4,w1],[w224,w2,w3,w0,w4,w1],[w51,w3,w0,w4,w1],[w279,w2,w3,w0,w4,w1],[0xff00f000ff00f0,w2,w3,w0,w4,w1],[w52,w2,w3,w32,w0,w4,w1],[w52,w2,w3,w0,w4,w1],[w52,w2,w32,w0,w4,w1],[w52,w2,w0,w4,w1],[w115,w2,w3,w0,w4,w1,w9],[w110,w2,w21,w3,w0,w4,w1],[w110,w2,w3,w0,w4,w1],[w151,w2,w0,w4,w1],[w82,w2,w3,w0,w4,w1,w9],[w2,w21,w3,w0,w4,w1,w152],[w2,w114,w3,w0,w4,w1],[w2,w148,w0,w4,w1],[w2,w112,w3,w0,w4,w1],[w2,w141,w3,w0,w4,w1],[w2,w54,w3,w0,w4,w1],[w2,w54,w3,w0,w4,w1,w9],[w2,w3,w113,w0,w4,w1],[w2,w3,w41,w0,w4,w1],[w2,w3,w41,w4,w1],[w2,w3,w90,w0,w4,w1],[w2,w3,w43,w0,w4,w1],[w2,w3,w48,w0,w4,w1],[w2,w3,w48,w0,w4,w1,w9],[w2,w3,w0,w111,w4,w1],[w2,w3,w0,w98,w4,w1],[w2,w3,w0,w91,w4,w1],[w2,w3,w0,w185,w4,w1],[w2,w3,w0,w280,w4,w1],[w2,w3,w0,0xff00f000ff00f000,w4,w1],[w2,w3,w0,w4,w229,w1],[w2,w3,w0,w4,w167,w1],[w2,w3,w0,w4,0xff0cff0cff0cff0c,w1],[w2,w3,w0,w4,w168,w1],[w2,w3,w0,w4,w1,w106],[w2,w3,w0,w4,w1,w153],[w2,w3,w0,w4,w1,w222],[w2,w3,w0,w4,w1,w140],[w2,w3,w0,w4,w1,w57],[w2,w3,w0,w4,w1,w281],[w2,w3,w0,w4,w1,w152],[w2,w3,w0,w4,w1,w169],[w2,w3,w0,w4,w140],[w2,w3,w102,w4,w1],[w2,w32,w0,w105,w4,w1],[w2,w0,w105,w4,w1],[w21,w3,w184,w0,w4,w1],[w3,w32,w0,w149,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqN : Zp true ZQ 6 Zgm := Zf (nl := 200) (nx := ZqL) (Zb ZcT 2428 [0xc2240e23e422f0e3,0x42f32f0e20e00e26,0xe05c21e0250e20e5,0xe05e601e10e5114,0xe20e2b330e2faf12,0x60e2b33220e16002,0x3300e30bf22114e,0xb1b1000e60332e70,0x10332e3b0e2b0e31,0xe390e11bf610e01,0x4e61318c119c0e2b,0xe00e50e10e20c0c,0xb0e10ac1e070e622,0x31b2001e100e1fbf,0xf2600310131b3832,0x8bccbcdc1060232b,0x6e0c5f1b5f02e10e,0xd0fc003d1008b8b,0xc83108d03633bf31,0x301e3d5f0e3884df,0x3cc4d0d6d3340e2b,0xe5f8c04b0011303,0x88bc2e09d5b005b0,0x9c30e803f0035b6d,0xd003e499f13f3f2f,0x11e40dc08d3d009,0xf34f051b53f8e401,0xfa1b1b25c575fac3,0xa43fb2f75c220075,0x5059badbdaadd1e,0x5df5f06004b034bf,0xb2b306f0091199ad,0xcbcb8b035bf07d82,0x40f83c2fd3fd0f30,0x6f00f3f777b7b20f,0x44f00f83d0fd0f31,0x66780fa0f1010066,0xf0fd0f72b3600e7b,0xb1b0e7d0f76c5c83,0xd0f776ca2f00d2f1,0x63faa5c7750f7d0f,0x9cbcb33f20f80f77,0x93f24fc0f2b3100e,0xf00308c26f005b83,0xa0573fa3fbdb0f6b,0x4f3b3fe2f5105a5,0x6fd4f325f9c314f3,0x5db0fa0f0e1d6e43,0xfdd5550ff0f40f,0x83f7e47d55c0f1e4,0xf4e046f02e6fb664,0x2ad90f0e0f001fe4,0xe54e066f00e256f0,0x261f6070f0510e01,0xf71f23ea0e1b2e27,0x60f002acca202290,0x10f0076f07bf12f0,0x1fbc0061f0e021f0,0x9f4c22ab2bd71f01,0xf0ea4e296f86f22a,0x270f0e2ec2201f10,0x155b9f055750ea1e,0x21f5eac9f31e5a6f,0xdda0e5dca5055e0f,0xe50024e0b6f02e2,0x6fecec231f00e500,0xe231f0e6b4e2bb2c,0xe1d6f0056b3e24c0,0x50e15e6bd9f30e50,0x8bf22083000e50e1,0xbe6f222e0b90f04b,0xe9fe9f01f2e0b5e4,0xf300f6f552e04b4b,0xe4be0f2e05e4bf9,0xb30007f4b5d0e4b0,0xcbb4e0b093b3b2b2,0x1e90af34c4cbbbb4,0x4e09981f81f22e0b,0x9bf906e91af3011,0xe017f97d0e90052e,0xf027f220076fabf2,0x51f2e06052f062,0xe00c12e020fe1ffc,0xf101e1072f0e1220,0x22037f223110e051,0x10d047fe1f08bbbf,0xec2eed57f222e0b0,0x62f1e0b1e8bcbfed,0xf1e8b0b72fededec,0x7f552e08b8b91f91,0x2f1e0dbfed06e8b6,0xfed40f13d11e0105,0xf3f754f54f30077,0x1e7bababecab4e0b,0x7b7ba1fa1f22e0b,0xebff3f05e7b774e,0xf3f00f7b00e7b52e,0xe0f1f002f660087f,0xf066000e60e00e61,0x92f0226644f80f92,0x12e082f07033f06,0xc21b0754f72351f6,0xe1b2254f0e754f76,0x56c74d700e1f92f1,0x56f0fbf2e050e2,0x38a7f97f033f2322,0xf1e0d1f0c1f0b7f9,0xe00cf61f0e041f30,0xf0050e25228cc7f0,0x6f01cf00e7f1e0d7,0xf0f7f6d71f05b22b,0xc1e0b0222cf38208,0x2f1e0b5e3c0b22a,0x3c2af2af44f44f0b,0x1e05e3c01011e03c,0x44fa0f0e3c0e0f1f,0x28f4c4cac220018f,0x2ec62f02f1e72efd,0x1e7abab31f82fec2,0x3cf5e70e1b100155,0xe7055052ff1f4cf7,0x38f750f7f0f778d0,0xf48f4af3afecac00,0x82f72fc1fec68f58,0x224c1e3b2e02270f,0x78f5af1013b3b0e0,0x1e3b01e1d1f088f1,0x5cf33f13e3b9c11,0xf33fc0f3b3b1e155,0xf4c4c10f4e0b0098,0x7af6af4c1e5b4cc1,0xaf5e5b4cf4f24c4c,0x5b21f4e05b5b8af8,0xaf9d5b1e0d1f005b,0xf1b1b5b5b0e1b559,0xa8f6cfb0f3e5b23,0xc6e23e0b2e20e0b0,0x8f1e0bb8f0b0b2e2,0x2e9b4e21e02e24cc,0xe2c4e55e00e50e0,0xd8f004e2c05f1b1b,0x4e51e00e50e8f1e0,0x1104e9bb4f300e9b,0x13f00e3215b5b03f,0x39e0133f2f911310,0x3e023f30030e1b22,0xcf7cf14f3306a5b3,0xf04f63302ca2faa8,0x4f22f330cb6baad2,0xc2c9e025f13309bd,0x5e005f0e2b0e3aa2,0x2b0e3119b9b9e022,0x2032f221e0b4f0e,0xe042f4e660f60050,0x60f250e2512f8f22,0x22f8f09f43f221e6,0x9f0e20c04e6a0e58,0x220e60e00e535f20,0x3320e02ae0220b2f,0xe00e5f4f295f95f,0xacf29cf273f20022,0x2e64f2e4ccf2bcf2,0x77f07fa8f18f7c7c,0x298f1e7c87f2238f,0xf3e7c53f1e7c17f2,0xe0552eabe07c7c83,0x4e1552e6bbe0330,0x5e6130f006619f10,0xe013311e00c0c600,0xe041f1e078f048f1,0xcb30f1e060106060,0xe1fb58f1efb29f1e,0x1f02e611d7f2e102,0xdcf149f60039f104,0x8f2efb68f2efb116,0x3fa7f2e10101efb8,0xe3093b3b2b2b319,0x15e066cbcb59f020,0xe1028f1e10e00e,0xf2e0c8f06fe01001,0x3f21b5e0e7f1e0e8,0x2b30e207b772232b,0xc6f2e0763f80e67,0x20e13314e01e6d6f,0xfe0d8f2e0b8f7e02,0xaa62ea2e2f2a5f05,0xa1b1becf160e01e6,0x4e4b3316f6626f3e,0x260e4b001e64b4b0,0xe73360b5f5e0fcf2,0x71000e67761e7062,0xe32247f60e7000e,0xa01df000e2077672,0x38ae067f057f1e07,0x70ecbc2f37f0e13,0xfb10e00e1086f5e,0x1032f046f0012f1e,0xc1e10222e10e00e,0xc96f2e0cd01df3e,0xf612f010e0ca6f2e,0x60166f02242f6039,0xe6b2c3f22e102211,0x11600e136f1cbcb2,0x6f12e6b000e1f5f,0x8b0e02e8b122f11,0x2e16f0df22116e1b,0x1cb1e3b012e3b300,0xe11e91e1f7f0600e,0xe3038cb3b2311220,0xe6f1e07f01df000,0x4f1e0fb49f6e0f6f,0x7011df0083385e0e,0xe09af007af6af2e0,0x3386e011f0e011f5,0x90e74f2e9a3f08f8,0xfe5f9999f974f74f,0xe109b9b1b1b606c5,0xb0e9d5f990e069f2,0xe1b55f7b0e55f2e7,0x2e72e7b771b1b106,0x3b3e77e01e7070e0,0x3e1be01103b0e02e,0x1b1e302214e1b4e5,0x220e1022624e51e,0x338ce04e51e9b1e3,0xe0220e051e073e2,0x3e00c200e21e00e2,0xc9f0e2b32338d3f2,0x2c2203310e7664ea,0xe6bd9f0e2b30e20e,0xe20e9b224e133134,0x4b302fe0f9f30030,0xf1e2b300233701df,0x33903fe00e93e01a,0xce04e8b0300110e9,0xb7b3e2b30e133131,0x300777b7b31bee07,0x70ea667703773e2b,0xe31b1b773703313,0x11c7f1013b3b3e2b,0xe011993b3b35e133,0x7fe0111df2e00af7,0x2e0a9f7e093369f0,0x234f235f05fe0b9f,0xe103af1e0aaf0ecb,0xe0111e01e100fb02,0x105fe05af2e04af7,0x9f00601e6124f97f,0xab055027f61e7005,0xf119faaf1011e7ab,0x2e10e02ecbb7f029,0x11bbbb055]) ZbC ZqK ZqM rfl (by decide +kernel)
def ZqO := Zd Zgm
set_option maxRecDepth 16384 in
lemma ZqP : 146 = Zgm.length := rfl
set_option maxRecDepth 16384 in
def Zgn : List (List Nat) := [[w103,w2,w3,w0,w4,w1],[w36,w2,w3,w0,w4,w1],[w15,w2,w3,w0,w4,w1],[w24,w2,w3,w0,w4,w1],[w34,w2,w3,w0,w4,w1],[w70,w2,w3,w0,w4,w1],[w62,w2,w3,w0,w4,w1],[w19,w2,w3,w0,w4,w1],[w66,w2,w3,w0,w4,w1],[w2,w10,w3,w0,w4,w1],[w2,w21,w3,w0,w4,w1],[w2,w3,w32,w0,w4,w1],[w2,w3,w0,w16,w4,w1],[w2,w3,w0,w4,w99,w1],[w2,w3,w0,w4,w7,w1],[w2,w3,w0,w4,w1,w55],[w2,w3,w0,w4,w1,w11],[w2,w3,w0,w4,w1,w9],[w3,w0,w4,w33,w1],[w3,w0,w4,w1,w18]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqQ : Zp true ZQ 7 Zgn := Zf (nl := 146) (nx := ZqO) (Zb ZcT 754 [0xc3e8f1b1e0cc38e4,0xe008f1b9c309f1bb,0x61e01e81e65f0e49,0xd04d80e0881b1b60,0x4f1e0cc15e45e803,0xe5f05fdc10e827fd,0xf0e49e0f7f25fac1,0xbd001e8dd42e84,0x801011e806d09d8d,0x6e40e8ad0e80e00e,0xe4f030f4fbc30e1d,0xf07f03017fdc3c5f,0xf82e1dae45c1e8c8,0xf40f90ff0f1e861,0xf7d5d01fc0f50f8,0xf20fe0fb0f1e8a,0xb6c65edb0e85c4e8,0x8f0096f0a8f0fc2a,0xfaa0e0e7f66f38f1,0x1f7edbaa9c297f98,0xf000edb31f2edb2,0x611f1e06c6060f01,0x2aa6d0a02271f060,0xfc25eeb27d5d70f,0xe0bb8c1b5ff5f1e,0xb6b6bac2c6f16b6b,0xeebe1f2eeb51f7ee,0x113d0102241f1e00,0x220f22e130f1e08c,0xf0e037f0e0c7fee0,0xf2e052f7e080e0d6,0x62f4bae060fbe072,0xe03e81f42e04b40f,0x81e086fb8f1e0bba,0xfe042f2e032f7e08,0x900f92f91e030f05,0x76f6e03e91f42e0,0x80e0d8f0e016f0e,0x2f8e082f2e0f1f7e,0x2f118d5e012f6e02,0xe03ea1f42e0180f0,0x7e080e057f0e0aba,0x11fce053f2e0d1f,0xfe01ba0fc1f1b9e,0xd7e063f2e0a2f0,0x7e0cc0e080e0fc0e,0xab1f0f13f1de003f,0xeabd2fdeab4e6f1e,0xd6db6c60eabe2f2,0x6f770e068f29f1e0,0xe003f077bc667fb,0x607006c6b2f0022f,0xf779d07041f0f2f0,0x5ebb7c0f50f43f23,0xf2ebbc2f9ebb4f6f,0x6fa6f000d10ebbc3,0x1e078f48f19fa7f3,0x71f0f2f12f0083f,0xb3b0e0eb8c114d01,0x3f003b3bdc1b7f13,0x1b0f73f2e1008c19,0xe0d3f2e0a3f00fe0,0xbd5e083f6e010fe,0xe080e046f0e0f8f0,0x5b90fb3f0e5bb4f0,0xf8e014fae034f7e0,0x1f21b0db0afe0b2,0x24f9e077f0e00e2c,0xf4e047fbe004fae0,0x9b0eb9e093f3e088,0x87f0e00e9be0f2,0xe0887e09e41e09e4,0x39f2e069f01e804f,0xafe09e41e09e4088,0x2e0d5f11e83e0880,0xe41eb1f9e408849f,0xf62fb3f13f1eb1f9,0xc1f70f2243f23f02,0x6f9c20259f28f1e8,0x8ad1e892f2273f00,0x8058fac20256f26f,0xfa3fa2f5c4e85c1e,0x1f21f34fd2ff1f52,0x32f51f24fc2f5e4d,0xd3f63f7e41c1c6e4,0xf31f14fe2f82f72f,0x2fe1f04fc3f5e453,0xf3e461f6e4dd1e84,924887]) ZbC ZqN ZqP rfl (by decide +kernel)
def ZqR := Zd Zgn
set_option maxRecDepth 16384 in
lemma ZqS : 20 = Zgn.length := rfl
set_option maxRecDepth 16384 in
def Zgo : List (List Nat) := [[w2,w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqT : Zp true ZQ 8 Zgo := Zf (nl := 20) (nx := ZqR) (Zb ZcT 32 [0xe1c7d2e1c5d7e1c,0xfc9c8d3ddccc6d0d,0xd8bcac9d4d85cad8,0x88cdd886cb]) ZbC ZqQ ZqS rfl (by decide +kernel)
def Zzd := Zd Zgo
set_option maxRecDepth 16384 in
lemma Zze : 1 = Zgo.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zpr : ZP true Zab ZQ 9 := Zs Zae ZqT (by decide +kernel)

def stop_T : Nat := 1953396550114939664
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,4,5),(1,4,6),(2,0,4),(3,0,8),(4,0,16),(5,6,38)]
set_option maxHeartbeats 0 in
lemma stop_B : Zu stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma stop_s_0 : Zc true stop_R stop_T (18446744069414584320,9,[3,0,1,2,4],false) := Zi (w := 32) stop_B Zae Zpr (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_Z : List ZD := [(18446744069414584320,9,[3,0,1,2,4],false)]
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
def stop_t : ZJ := (stop_C.map (ZM true stop_Z),[],[[]],[4,8,9,12,16,17,20,24,25,28,36,38,39,40,41,43,44,46,47,48,49,51,52,56,57,59,60],[0,1,2,3,5,6,7,10,11,13,14,15,18,19,21,22,23,26,27,29,30,31,32,33,34,35,37,42,45,50,53,54,55,58,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_tp : ZG true stop_R stop_T stop_t := ZA (Zt stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [16,256,512,4096,65536,131072,1048576,16777216,33554432,268435456,68719476736,274877906944,549755813888,1099511627776,2199023255552,8796093022208,17592186044416,70368744177664,140737488355328,281474976710656,562949953421312,2251799813685248,4503599627370496,72057594037927936,144115188075855872,576460752303423488,1152921504606846976]
def stop_QM : List Nat := [1,2,4,8,32,64,128,1024,2048,8192,16384,32768,262144,524288,2097152,4194304,8388608,67108864,134217728,536870912,1073741824,2147483648,4294967296,8589934592,17179869184,34359738368,137438953472,4398046511104,35184372088832,1125899906842624,9007199254740992,18014398509481984,36028797018963968,288230376151711744,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := Zd stop_t.cuts
def stop_K16 := Zd (stop_t.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_cfg : ZH true stop_R stop_T stop_E stop_t 1 1 137438953471 27 37 137438953472 (ofL [137438953473,2251799813701632,268435456,4398046511136,72057594038452224,8589934592,140737488356352,16777216,274877906946,4503599627403264,536870912,8796093022272,144115188076904448,17179869184,281474976712704,33554432,4]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,549755813887]) stop_PM stop_QM stop_C16 stop_K16 := Zv stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def stop_d_9 : List (List Nat) := [[w2,w3,w0,w4,w1,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_l_9 : Zp true stop_T 9 stop_d_9 := Zf (nl := 0) (nx := []) (Zb stop_P 2 [200672]) stop_cfg (Zr true stop_T 8) rfl rfl (by decide +kernel)
def stop_x_9 := Zd stop_d_9
set_option maxRecDepth 16384 in
lemma stop_n_9 : 1 = stop_d_9.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_L : ZP true stop_R stop_T 10 := Zs stop_B stop_l_9 (by decide +kernel)

def Zcm : Nat := 792082670686178046
def ZdM : List Nat := [0,1,2,3]
def Zps : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
lemma Zkx : Zu Zcm ZdM Zps = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zpt : List ZD := []
lemma Zot : ∀ p ∈ Zpt, Zc true ZdM Zcm p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZxQ : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zie : ZJ := (ZxQ.map (ZM true Zpt),[],[[]],[1,2,3,4,5,6,7,9,11],[0,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvZ : ZG true ZdM Zcm Zie := ZA (Zt Zot (by decide +kernel)) (by decide +kernel)
def Zwa : List Nat := [2,4,8,16,32,64,128,512,2048]
def Zwb : List Nat := [1,256,1024,4096,8192,16384,32768]
def ZqU := Zd Zie.cuts
def ZqV := Zd (Zie.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqW : ZH true ZdM Zcm Zps Zie 0 0 127 9 7 128 72624976668147841 9223372036854775807 Zwa Zwb ZqU ZqV := Zv Zkx ZvZ (by decide +kernel)
set_option maxRecDepth 16384 in
def ZxR : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zgp : List (List Nat) := [[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqX : Zp true Zcm 3 Zgp := Zf (nl := 0) (nx := []) (Zb ZxR 0 []) ZqW (Zr true Zcm 2) rfl rfl (by decide +kernel)
def Zzf := Zd Zgp
set_option maxRecDepth 16384 in
lemma Zzg : 1 = Zgp.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxS : ZP true ZdM Zcm 4 := Zs Zkx ZqX (by decide +kernel)

def Zcn : Nat := 646839366466537722
def ZdN : List Nat := [0,1,2,3]
def Zpu : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
lemma Zif : Zu Zcn ZdN Zpu = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zpv : List ZD := []
lemma Zou : ∀ p ∈ Zpv, Zc true ZdN Zcn p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZxT : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zig : ZJ := (ZxT.map (ZM true Zpv),[],[[]],[1,3,4,5,6,7,11],[0,2,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwc : ZG true ZdN Zcn Zig := ZA (Zt Zou (by decide +kernel)) (by decide +kernel)
def Zwd : List Nat := [2,8,16,32,64,128,2048]
def Zwe : List Nat := [1,4,256,512,1024,4096,8192,16384,32768]
def ZqY := Zd Zig.cuts
def ZqZ := Zd (Zig.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zra : ZH true ZdN Zcn Zpu Zig 0 0 511 7 9 512 18049651735527937 9223372036854775807 Zwd Zwe ZqY ZqZ := Zv Zif Zwc (by decide +kernel)
set_option maxRecDepth 16384 in
def ZxU : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zgq : List (List Nat) := [[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrb : Zp true Zcn 3 Zgq := Zf (nl := 0) (nx := []) (Zb ZxU 0 []) Zra (Zr true Zcn 2) rfl rfl (by decide +kernel)
def Zzh := Zd Zgq
set_option maxRecDepth 16384 in
lemma Zzi : 1 = Zgq.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zpw : ZP true ZdN Zcn 4 := Zs Zif Zrb (by decide +kernel)

def Zco : Nat := 9870352142957185274
def ZdO : List Nat := [0,1,2,3]
def Zpx : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
lemma ZdP : Zu Zco ZdO Zpx = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zpy : List ZD := []
lemma Zov : ∀ p ∈ Zpy, Zc true ZdO Zco p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZxV : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zih : ZJ := (ZxV.map (ZM true Zpy),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwf : ZG true ZdO Zco Zih := ZA (Zt Zov (by decide +kernel)) (by decide +kernel)
def Zwg : List Nat := [2,8,16,32,64,128,2048,32768]
def Zwh : List Nat := [1,4,256,512,1024,4096,8192,16384]
def Zrc := Zd Zih.cuts
def Zrd := Zd (Zih.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zre : ZH true ZdO Zco Zpx Zih 0 0 255 8 8 256 72340172838076673 18446744073709551615 Zwg Zwh Zrc Zrd := Zv ZdP Zwf (by decide +kernel)
set_option maxRecDepth 16384 in
def ZxW : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zgr : List (List Nat) := [[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrf : Zp true Zco 3 Zgr := Zf (nl := 0) (nx := []) (Zb ZxW 0 []) Zre (Zr true Zco 2) rfl rfl (by decide +kernel)
def Zzj := Zd Zgr
set_option maxRecDepth 16384 in
lemma Zzk : 1 = Zgr.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zky : ZP true ZdO Zco 4 := Zs ZdP Zrf (by decide +kernel)

def ZaN : Nat := 38562046048534522
def ZbQ : List Nat := [0,1,2,3,4]
def Zpz : List (Nat × Nat × Nat) := [(0,0,1),(1,17,19),(2,0,4),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
lemma ZcU : Zu ZaN ZbQ Zpz = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zrg : Zc true ZbQ ZaN (3435973836,4,[0,2,3,4],false) := Zi (w := 2) ZcU Zkx ZxS (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zrh : Zc true ZbQ ZaN (252645135,4,[0,1,3,4],false) := Zi (w := 0) ZcU Zif Zpw (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zri : Zc true ZbQ ZaN (16711935,4,[0,1,2,4],false) := Zi (w := 0) ZcU ZdP Zky (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zkz : List ZD := [(3435973836,4,[0,2,3,4],false),(252645135,4,[0,1,3,4],false),(16711935,4,[0,1,2,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zow : ∀ p ∈ Zkz, Zc true ZbQ ZaN p := by
  intro p hp
  simp only [Zkz, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Zrg
  · exact Zrh
  · exact Zri
set_option maxRecDepth 16384 in
def ZxX : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
def Zii : ZJ := (ZxX.map (ZM true Zkz),[],[[]],[1,3,4,5,6,7,8,9,10,11,12,13,14,15,19,23],[0,2,16,17,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwi : ZG true ZbQ ZaN Zii := ZA (Zt Zow (by decide +kernel)) (by decide +kernel)
def Zwj : List Nat := [2,8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,524288,8388608]
def Zwk : List Nat := [1,4,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def Zrj := Zd Zii.cuts
def Zrk := Zd (Zii.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zgs : ZH true ZbQ ZaN Zpz Zii 3 3 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) Zwj Zwk Zrj Zrk := Zv ZcU Zwi (by decide +kernel)
set_option maxRecDepth 16384 in
def ZkA : List (List Nat) := [[2,3,0,1,5,4,6]]
set_option maxRecDepth 16384 in
def Zgt : List (List Nat) := [[w14,w26,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrl : Zp true ZaN 3 Zgt := Zf (nl := 0) (nx := []) (Zb ZkA 0 []) Zgs (Zr true ZaN 2) rfl rfl (by decide +kernel)
def Zrm := Zd Zgt
set_option maxRecDepth 16384 in
lemma Zrn : 1 = Zgt.length := rfl
set_option maxRecDepth 16384 in
def Zgu : List (List Nat) := [[w14,w2,w0,w4,w1],[w2,w56,w0,w4,w1],[w2,w3,w26,w4,w1],[w2,w3,w4,w1,w11]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zro : Zp true ZaN 4 Zgu := Zf (nl := 1) (nx := Zrm) (Zb ZkA 2 [17]) Zgs Zrl Zrn rfl (by decide +kernel)
def Zrp := Zd Zgu
set_option maxRecDepth 16384 in
lemma Zrq : 4 = Zgu.length := rfl
set_option maxRecDepth 16384 in
def Zgv : List (List Nat) := [[w2,w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrr : Zp true ZaN 5 Zgv := Zf (nl := 4) (nx := Zrp) (Zb ZkA 12 [0x3600251e03421]) Zgs Zro Zrq rfl (by decide +kernel)
def Zzl := Zd Zgv
set_option maxRecDepth 16384 in
lemma Zzm : 1 = Zgv.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxY : ZP true ZbQ ZaN 6 := Zs ZcU Zrr (by decide +kernel)

def ZbR : Nat := 2893606913523066920
def ZcV : List Nat := [0,1,2]
def ZpA : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
lemma Zcp : Zu ZbR ZcV ZpA = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zrs : Zc true ZcV ZbR (170,3,[1,2],false) := Zi (w := 1) Zcp ZcJ Zge (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZkB : List ZD := [(170,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zox : ∀ p ∈ ZkB, Zc true ZcV ZbR p := by
  intro p hp
  simp only [ZkB, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zrs
set_option maxRecDepth 16384 in
def ZxZ : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zij : ZJ := (ZxZ.map (ZM true ZkB),[],[[]],[3,5],[0,1,2,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwl : ZG true ZcV ZbR Zij := ZA (Zt Zox (by decide +kernel)) (by decide +kernel)
def Zwm : List Nat := [8,32]
def Zwn : List Nat := [1,2,4,16,64,128]
def Zrt := Zd Zij.cuts
def Zru := Zd (Zij.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrv : ZH true ZcV ZbR ZpA Zij 1 1 63 2 6 64 65 4095 Zwm Zwn Zrt Zru := Zv Zcp Zwl (by decide +kernel)
set_option maxRecDepth 16384 in
def Zya : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zgw : List (List Nat) := [[w2,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrw : Zp true ZbR 3 Zgw := Zf (nl := 0) (nx := []) (Zb Zya 2 [480]) Zrv (Zr true ZbR 2) rfl rfl (by decide +kernel)
def Zzn := Zd Zgw
set_option maxRecDepth 16384 in
lemma Zzo : 1 = Zgw.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zik : ZP true ZcV ZbR 4 := Zs Zcp Zrw (by decide +kernel)

def ZbS : Nat := 621506232009623712
def ZcW : List Nat := [0,1,2,3]
def ZpB : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
lemma Zil : Zu ZbS ZcW ZpB = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zrx : Zc true ZcW ZbS (52428,4,[0,2,3],false) := Zi (w := 2) Zil Zcp Zik (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZkC : List ZD := [(52428,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zoy : ∀ p ∈ ZkC, Zc true ZcW ZbS p := by
  intro p hp
  simp only [ZkC, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zrx
set_option maxRecDepth 16384 in
def Zyb : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zim : ZJ := (Zyb.map (ZM true ZkC),[],[[]],[5,7,11],[0,1,2,3,4,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwo : ZG true ZcW ZbS Zim := ZA (Zt Zoy (by decide +kernel)) (by decide +kernel)
def Zwp : List Nat := [32,128,2048]
def Zwq : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384,32768]
def Zry := Zd Zim.cuts
def Zrz := Zd (Zim.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrA : ZH true ZcW ZbS ZpB Zim 1 1 8191 3 13 8192 67117057 549755813887 Zwp Zwq Zry Zrz := Zv Zil Zwo (by decide +kernel)
set_option maxRecDepth 16384 in
def Zyc : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zgx : List (List Nat) := [[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrB : Zp true ZbS 4 Zgx := Zf (nl := 0) (nx := []) (Zb Zyc 2 [2016]) ZrA (Zr true ZbS 3) rfl rfl (by decide +kernel)
def Zzp := Zd Zgx
set_option maxRecDepth 16384 in
lemma Zzq : 1 = Zgx.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyd : ZP true ZcW ZbS 5 := Zs Zil ZrB (by decide +kernel)

def Zcq : Nat := 9262356915991249034
def ZdQ : List Nat := [0,1,2,3]
def ZpC : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
lemma ZkD : Zu Zcq ZdQ ZpC = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZpD : List ZD := []
lemma Zoz : ∀ p ∈ ZpD, Zc true ZdQ Zcq p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def Zye : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zin : ZJ := (Zye.map (ZM true ZpD),[],[[]],[1,3,7,15],[0,2,4,5,6,8,9,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwr : ZG true ZdQ Zcq Zin := ZA (Zt Zoz (by decide +kernel)) (by decide +kernel)
def Zws : List Nat := [2,8,128,32768]
def Zwt : List Nat := [1,4,16,32,64,256,512,1024,2048,4096,8192,16384]
def ZrC := Zd Zin.cuts
def ZrD := Zd (Zin.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrE : ZH true ZdQ Zcq ZpC Zin 0 0 4095 4 12 4096 68736258049 281474976710655 Zws Zwt ZrC ZrD := Zv ZkD Zwr (by decide +kernel)
set_option maxRecDepth 16384 in
def Zyf : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zgy : List (List Nat) := [[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrF : Zp true Zcq 3 Zgy := Zf (nl := 0) (nx := []) (Zb Zyf 0 []) ZrE (Zr true Zcq 2) rfl rfl (by decide +kernel)
def Zzr := Zd Zgy
set_option maxRecDepth 16384 in
lemma Zzs : 1 = Zgy.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyg : ZP true ZdQ Zcq 4 := Zs ZkD ZrF (by decide +kernel)

def Zcr : Nat := 12460524401540771052
def ZdR : List Nat := [0,1,2,3]
def ZpE : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
lemma ZdS : Zu Zcr ZdR ZpE = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZpF : List ZD := []
lemma ZoA : ∀ p ∈ ZpF, Zc true ZdR Zcr p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def Zyh : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zio : ZJ := (Zyh.map (ZM true ZpF),[],[[]],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwu : ZG true ZdR Zcr Zio := ZA (Zt ZoA (by decide +kernel)) (by decide +kernel)
def Zwv : List Nat := [4,8,32,64,128,1024,2048,8192,32768]
def Zww : List Nat := [1,2,16,256,512,4096,16384]
def ZrG := Zd Zio.cuts
def ZrH := Zd (Zio.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrI : ZH true ZdR Zcr ZpE Zio 0 0 127 9 7 128 72624976668147841 9223372036854775807 Zwv Zww ZrG ZrH := Zv ZdS Zwu (by decide +kernel)
set_option maxRecDepth 16384 in
def Zyi : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zgz : List (List Nat) := [[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrJ : Zp true Zcr 3 Zgz := Zf (nl := 0) (nx := []) (Zb Zyi 0 []) ZrI (Zr true Zcr 2) rfl rfl (by decide +kernel)
def Zzt := Zd Zgz
set_option maxRecDepth 16384 in
lemma Zzu : 1 = Zgz.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZkE : ZP true ZdR Zcr 4 := Zs ZdS ZrJ (by decide +kernel)

def Zcs : Nat := 12948046500200494
def ZdT : List Nat := [0,1,2,3]
def ZpG : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
lemma Zip : Zu Zcs ZdT ZpG = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZpH : List ZD := []
lemma ZoB : ∀ p ∈ ZpH, Zc true ZdT Zcs p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def Zyj : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Ziq : ZJ := (Zyj.map (ZM true ZpH),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwx : ZG true ZdT Zcs Ziq := ZA (Zt ZoB (by decide +kernel)) (by decide +kernel)
def Zwy : List Nat := [2,4,8,32]
def Zwz : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def ZrK := Zd Ziq.cuts
def ZrL := Zd (Ziq.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrM : ZH true ZdT Zcs ZpG Ziq 0 0 4095 4 12 4096 68736258049 281474976710655 Zwy Zwz ZrK ZrL := Zv Zip Zwx (by decide +kernel)
set_option maxRecDepth 16384 in
def Zyk : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgA : List (List Nat) := [[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrN : Zp true Zcs 3 ZgA := Zf (nl := 0) (nx := []) (Zb Zyk 0 []) ZrM (Zr true Zcs 2) rfl rfl (by decide +kernel)
def Zzv := Zd ZgA
set_option maxRecDepth 16384 in
lemma Zzw : 1 = ZgA.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpI : ZP true ZdT Zcs 4 := Zs Zip ZrN (by decide +kernel)

def ZbT : Nat := 12465028069888666876
def ZcX : List Nat := [0,1,2,3]
def ZpJ : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
lemma ZcY : Zu ZbT ZcX ZpJ = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZrO : Zc true ZcX ZbT (65280,3,[0,1,2],false) := Zi (w := 8) ZcY ZaR Zbh (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZkF : List ZD := [(65280,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoC : ∀ p ∈ ZkF, Zc true ZcX ZbT p := by
  intro p hp
  simp only [ZkF, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZrO
set_option maxRecDepth 16384 in
def Zyl : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zir : ZJ := (Zyl.map (ZM true ZkF),[],[[]],[2,3,4,5,6,7,10,11,13,15],[0,1,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwA : ZG true ZcX ZbT Zir := ZA (Zt ZoC (by decide +kernel)) (by decide +kernel)
def ZwB : List Nat := [4,8,16,32,64,128,1024,2048,8192,32768]
def ZwC : List Nat := [1,2,256,512,4096,16384]
def ZrP := Zd Zir.cuts
def ZrQ := Zd (Zir.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrR : ZH true ZcX ZbT ZpJ Zir 1 1 63 10 6 64 18300341342965825 1152921504606846975 ZwB ZwC ZrP ZrQ := Zv ZcY ZwA (by decide +kernel)
set_option maxRecDepth 16384 in
def Zym : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgB : List (List Nat) := [[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrS : Zp true ZbT 3 ZgB := Zf (nl := 0) (nx := []) (Zb Zym 1 [0]) ZrR (Zr true ZbT 2) rfl rfl (by decide +kernel)
def Zzx := Zd ZgB
set_option maxRecDepth 16384 in
lemma Zzy : 1 = ZgB.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZkG : ZP true ZcX ZbT 4 := Zs ZcY ZrS (by decide +kernel)

def Zba : Nat := 626009900357519536
def Zct : List Nat := [0,1,2,3]
def ZpK : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
lemma ZcZ : Zu Zba Zct ZpK = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZrT : Zc true Zct Zba (52428,4,[0,2,3],false) := Zi (w := 2) ZcZ Zcp Zik (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrU : Zc true Zct Zba (43690,4,[1,2,3],false) := Zi (w := 1) ZcZ ZbH ZcL (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZkH : List ZD := [(52428,4,[0,2,3],false),(43690,4,[1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoD : ∀ p ∈ ZkH, Zc true Zct Zba p := by
  intro p hp
  simp only [ZkH, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ZrT
  · exact ZrU
set_option maxRecDepth 16384 in
def Zyn : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
set_option maxRecDepth 16384 in
def Zis : ZJ := (Zyn.map (ZM true ZkH),[],[[]],[4,5,7,11],[0,1,2,3,6,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwD : ZG true Zct Zba Zis := ZA (Zt ZoD (by decide +kernel)) (by decide +kernel)
def ZwE : List Nat := [16,32,128,2048]
def ZwF : List Nat := [1,2,4,8,64,256,512,1024,4096,8192,16384,32768]
def ZrV := Zd Zis.cuts
def ZrW := Zd (Zis.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZgC : ZH true Zct Zba ZpK Zis 2 2 4095 4 12 4096 68736258049 281474976710655 ZwE ZwF ZrV ZrW := Zv ZcZ ZwD (by decide +kernel)
set_option maxRecDepth 16384 in
def ZkI : List (List Nat) := [[0,1,2,3,4,5,6]]
set_option maxRecDepth 16384 in
def ZgD : List (List Nat) := [[w34,w62,w2,w3],[w282,w3,w0,w4],[w52,w2,w0,w4],[w137,w3,w0,w4],[w2,w148,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrX : Zp true Zba 3 ZgD := Zf (nl := 0) (nx := []) (Zb ZkI 0 []) ZgC (Zr true Zba 2) rfl rfl (by decide +kernel)
def ZrY := Zd ZgD
set_option maxRecDepth 16384 in
lemma ZrZ : 5 = ZgD.length := rfl
set_option maxRecDepth 16384 in
def ZgE : List (List Nat) := [[w34,w2,w3,w0,w4],[w62,w2,w3,w0,w4],[w2,w3,w32,w0,w4],[w2,w3,w0,w4,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsa : Zp true Zba 4 ZgE := Zf (nl := 5) (nx := ZrY) (Zb ZkI 10 [0x615403122]) ZgC ZrX ZrZ rfl (by decide +kernel)
def Zsb := Zd ZgE
set_option maxRecDepth 16384 in
lemma Zsc : 4 = ZgE.length := rfl
set_option maxRecDepth 16384 in
def ZgF : List (List Nat) := [[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsd : Zp true Zba 5 ZgF := Zf (nl := 4) (nx := Zsb) (Zb ZkI 10 [0x32545e05e13e0]) ZgC Zsa Zsc rfl (by decide +kernel)
def Zzz := Zd ZgF
set_option maxRecDepth 16384 in
lemma ZzA : 1 = ZgF.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpL : ZP true Zct Zba 6 := Zs ZcZ Zsd (by decide +kernel)

def ZN : Nat := 255494616517423872
def ZZ : List Nat := [0,1,2,3,4]
def ZpM : List (Nat × Nat × Nat) := [(0,14,15),(1,8,10),(2,11,15),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
lemma Zaf : Zu ZN ZZ ZpM = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zse : Zc true ZZ ZN (3435973836,5,[0,2,4,3],false) := Zi (w := 2) Zaf Zil Zyd (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsf : Zc true ZZ ZN (252645135,4,[4,0,3,1],false) := Zi (w := 0) Zaf Zif Zpw (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsg : Zc true ZZ ZN (3233857728,4,[0,3,4],false) := Zi (w := 6) Zaf Zcp Zik (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsh : Zc true ZZ ZN (16711935,4,[4,0,1,2],false) := Zi (w := 0) Zaf ZkD Zyg (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsi : Zc true ZZ ZN (4278255360,4,[4,1,2,0],true) := Zi (w := 8) Zaf ZdS ZkE (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsj : Zc true ZZ ZN (1431655765,4,[3,4,2,1],false) := Zi (w := 0) Zaf Zip ZpI (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsk : Zc true ZZ ZN (4294901760,4,[3,2,1,0],true) := Zi (w := 16) Zaf ZcY ZkG (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsl : Zc true ZZ ZN (2694881440,4,[1,3,4],false) := Zi (w := 5) Zaf ZbH ZcL (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsm : Zc true ZZ ZN (2290649224,4,[2,4,3],false) := Zi (w := 3) Zaf ZbH ZcL (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsn : Zc true ZZ ZN (2863311530,7,[1,2,3,4],false) := Zi (w := 1) Zaf ZbI ZvF (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZoE : Zc true ZZ ZN (2155905152,3,[3,4],false) := Zi (w := 7) Zaf ZcJ Zge (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZoF : Zc true ZZ ZN (286331153,3,[3,4,2],false) := Zi (w := 0) Zaf Zaq Zav (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZoG : Zc true ZZ ZN (16711680,3,[2,1,0],true) := Zi (w := 16) Zaf Zaq Zav (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZoH : Zc true ZZ ZN (4042322160,6,[0,1,3,4],false) := Zi (w := 4) Zaf ZcZ ZpL (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZoI : Zc true ZZ ZN (2863267840,3,[3,2,1],true) := Zi (w := 17) Zaf ZaR Zbh (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZoJ : Zc true ZZ ZN (2852170240,3,[4,1,2],true) := Zi (w := 9) Zaf ZaR Zbh (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZoK : Zc true ZZ ZN (572662306,3,[3,4,2],false) := Zi (w := 1) Zaf Zaq Zav (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZoL : Zc true ZZ ZN (168430090,3,[4,3,1],false) := Zi (w := 1) Zaf Zaq Zav (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZkJ : List ZD := [(3435973836,5,[0,2,4,3],false),(252645135,4,[4,0,3,1],false),(3233857728,4,[0,3,4],false),(16711935,4,[4,0,1,2],false),(4278255360,4,[4,1,2,0],true),(1431655765,4,[3,4,2,1],false),(4294901760,4,[3,2,1,0],true),(2694881440,4,[1,3,4],false),(2290649224,4,[2,4,3],false),(2863311530,7,[1,2,3,4],false),(2155905152,3,[3,4],false),(286331153,3,[3,4,2],false),(16711680,3,[2,1,0],true),(4042322160,6,[0,1,3,4],false),(2863267840,3,[3,2,1],true),(2852170240,3,[4,1,2],true),(572662306,3,[3,4,2],false),(168430090,3,[4,3,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoM : ∀ p ∈ ZkJ, Zc true ZZ ZN p := by
  intro p hp
  simp only [ZkJ, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Zse
  · exact Zsf
  · exact Zsg
  · exact Zsh
  · exact Zsi
  · exact Zsj
  · exact Zsk
  · exact Zsl
  · exact Zsm
  · exact Zsn
  · exact ZoE
  · exact ZoF
  · exact ZoG
  · exact ZoH
  · exact ZoI
  · exact ZoJ
  · exact ZoK
  · exact ZoL
set_option maxRecDepth 16384 in
def Zyo : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(9,[(0,0,2)]),(9,[(2,0,2)]),(9,[(0,0,3)]),(9,[(2,0,3)]),(9,[(0,1,2)]),(9,[(2,1,2)]),(9,[(0,1,3)]),(9,[(2,1,3)]),(9,[(0,2,3)]),(9,[(1,2,3)]),(9,[(2,2,3)]),(9,[(3,2,3)]),(10,[]),(9,[(1,2,3),(2,0,2)]),(9,[(2,2,3),(2,0,2)]),(9,[(1,2,3),(0,0,2)]),(9,[(2,2,3),(0,0,2)]),(11,[]),(9,[(1,2,3),(0,1,4)]),(12,[]),(9,[(2,0,2),(2,1,4)]),(9,[(0,0,3),(2,1,4)]),(13,[]),(14,[]),(9,[(1,2,3),(0,0,4)]),(9,[(0,0,2),(2,3,4)]),(9,[(2,2,3),(0,0,2),(2,3,5)]),(9,[(2,0,2),(2,3,4)]),(13,[(0,2,3)]),(13,[(2,2,3)]),(15,[]),(9,[(0,0,3),(2,2,4)]),(13,[(1,2,3)]),(13,[(3,2,3)]),(9,[(2,0,3),(2,2,4)]),(16,[]),(17,[]),(9,[(0,1,2),(2,0,4)]),(9,[(0,1,2),(2,3,4)]),(9,[(2,1,2),(2,3,4)]),(9,[(0,1,3),(2,2,4)]),(9,[(3,2,3),(0,1,3),(2,2,5)]),(13,[(3,2,3),(2,2,3)]),(9,[(0,1,3),(1,2,3)]),(13,[(1,2,3),(0,0,4)]),(13,[(1,2,3),(0,1,4)]),(9,[(3,2,3),(0,1,3)]),(9,[(2,1,3),(2,0,4)]),(9,[(2,1,3),(2,2,4)]),(9,[(2,1,3),(3,2,3)]),(13,[(0,2,3),(2,0,4)]),(13,[(0,2,3),(2,1,4)])]
set_option maxRecDepth 16384 in
def Zit : ZJ := (Zyo.map (ZM true ZkJ),[],[[]],[8,9,12,13,15,16,17,19,23,24,25],[0,1,2,3,4,5,6,7,10,11,14,18,20,21,22,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwG : ZG true ZZ ZN Zit := ZA (Zt ZoM (by decide +kernel)) (by decide +kernel)
def ZwH : List Nat := [256,512,4096,8192,32768,65536,131072,524288,8388608,16777216,33554432]
def ZwI : List Nat := [1,2,4,8,16,32,64,128,1024,2048,16384,262144,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def Zso := Zd Zit.cuts
def Zsp := Zd (Zit.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zbi : ZH true ZZ ZN ZpM Zit 62 62 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) ZwH ZwI Zso Zsp := Zv Zaf ZwG (by decide +kernel)
set_option maxRecDepth 16384 in
def Zcu : List (List Nat) := [[29,2,22,27,8,4,33,1,32,5,40,42,18,46,34,28],[39,43,20,38,19,10,21,12,11,13,16,31,17,15,14,30],[9,0,62,63,64,66,65,37,68,67,24,69,6,70,72,73],[71,74,75,76,77,78,79,80,54,55,41,44,81,85,90,86],[83,84,99,98,87,91,97,96,92,93,95,88,89,94,82,60],[50,35,49,52,103,107,106,101,100,102,104,105,53,58,109,3],[108,48,25,23,138,110,111,136,122,114,113,148,147,149,119,123],[121,118,117,112,116,115,120,133,137,125,145,144,143,146,141,142],[127,128,134,150,151,153,139,124,152,129,131,140,132,135,130,126],[26,182,199,198,161,200,197,183,193,228,238,184,192,205,202,231],[240,188,206,201,222,221,191,56,229,162,211,230,212,159,160,163],[209,235,210,173,174,207,185,165,203,171,208,158,204,187,190,189],[175,194,196,195,154,234,186,219,168,236,170,220,166,237,215,224],[216,225,179,213,233,232,241,242,155,156,157,169,164,167,172,176],[178,177,180,181,214,217,218,243,223,226,227,239,45,244,7,245],[246,251,61,250,249,247,248,36,51,291,303,290,293,310,300,261],[267,255,257,254,253,59,252,266,304,294,309]]
set_option maxRecDepth 16384 in
def ZgG : List (List Nat) := [[0x33bbbb0033bbbb00,w3,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsq : Zp true ZN 3 ZgG := Zf (nl := 0) (nx := []) (Zb Zcu 0 []) Zbi (Zr true ZN 2) rfl rfl (by decide +kernel)
def Zsr := Zd ZgG
set_option maxRecDepth 16384 in
lemma Zss : 1 = ZgG.length := rfl
set_option maxRecDepth 16384 in
def ZgH : List (List Nat) := [[w82,w116,w0,w4,w1],[w15,w186,w3,w0,w1],[w186,w3,w0,w1,w9],[w115,w116,w3,w4,w1],[w116,w3,w48,w4,w1],[w15,w170,w3,w0,w1],[w15,w142,w14,w3,w0],[w15,w171,w3,w0,w1],[0xccff0000ccff00,w2,w3,w0,w1],[w46,w143,w14,w3,w0],[w187,w14,w3,w0,w4],[w187,w14,w3,w0,w1],[w115,w14,w54,w4,w1],[w82,w14,w48,w4,w1],[w82,w94,w22,w0,w4],[w230,w54,w0,w4,w1],[w14,w54,w48,w4,w1],[w36,w2,w3,w227,w4],[w15,w283,w14,w3,w0],[w170,w3,w0,w117,w1],[w170,w3,w0,w1,w9],[w95,w3,w0,w117,w1],[w95,w3,w0,w144,w1],[w166,w2,w3,w0,w9],[w188,w2,w3,w41,w1],[w115,w116,w54,w4,w1],[w189,w94,w3,w0,w4],[w189,w2,w54,w0,w4],[w189,w2,w3,w48,w4],[w75,w190,w2,w4,w1],[w82,w191,w48,w4,w1],[w230,w3,w48,w4,w1],[w116,w54,w48,w4,w1],[w14,w3,w284,w4,w1],[w191,w3,w48,w4,w1],[w130,w3,w48,w4,w1],[w171,w3,w0,w1,w9],[w171,w0,w4,w172,w1],[w15,0x88aa880088aa88,w3,w0,w1],[0x3030c0c03030c0c0,w190,w2,w4,w1],[w75,0x30ff000030ff0000,w2,w3,w4],[0x30bababa30bababa,w3,w0,w4,w1],[w14,w3,0xf0f08000f0f08000,w4,w1],[0xa8a8a888a8a8a888,w3,w48,w4,w1],[w2,w3,0xcfcfc000cfcfc000,w4,w1],[w2,w3,0xfcfc0cccfcfc0ccc,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjQ : Zp true ZN 4 ZgH := Zf (nl := 1) (nx := Zsr) (Zb Zcu 1 [124]) Zbi Zsq Zss rfl (by decide +kernel)
def ZjR := Zd ZgH
set_option maxRecDepth 16384 in
lemma ZjS : 46 = ZgH.length := rfl
set_option maxRecDepth 16384 in
def Zhk : List (List Nat) := [[w36,w14,w3,w22,w4,w1],[w15,w14,w3,w0,w44,w1],[w15,w14,w3,w0,w4,w9],[w34,w14,w3,w32,w4,w1],[w46,w14,w3,w0,w44,w4],[w46,w14,w3,w0,w1,w9],[w46,w2,w3,w22,w0,w9],[w228,w14,w3,w0,w4,w1],[w139,w14,w3,w0,w4,w1],[w15,w285,w2,w3,w0,w1],[w231,w14,w3,w0,w4,w1],[w82,w2,w54,w0,w4,w1],[w14,w3,w192,w0,w4,w1],[w36,w24,w2,w3,w0,w9],[w36,w46,w19,w2,w3,w4],[w36,w46,w14,w3,w0,w4],[w36,w19,w2,w3,w4,w9],[w36,w14,w3,w0,w4,w9],[w15,w95,w3,w0,w1],[w15,w24,w14,w3,w0,w1],[w15,w173,w2,w3,w0,w1],[w15,w46,w87,w2,w3,w0],[w15,w46,w14,w3,w0,w4],[w15,w46,w14,w3,w0,w1],[w15,w14,w21,w3,w0,w1],[w15,w2,w3,w0,w118,w1],[w15,w2,w3,w0,w117,w1],[w186,w3,w0,w44,w4,w1],[w186,w3,w0,w4,w1],[w24,w14,w3,w0,w1,w9],[w24,w2,w3,w22,w0,w9],[w131,w46,w2,w3,w0,w4],[w46,w14,w3,w22,w0,w4],[w46,w2,w10,w3,w22,w4],[w87,w2,w54,w0,w4,w1],[w116,w3,w0,w4,w1],[w116,w3,w0,w4,w1,w9],[w14,w21,w3,w0,w1,w9],[w14,w3,w32,w22,w4,w1],[w14,w3,w22,w0,w4,w9],[w14,w3,w0,w44,w4,w9],[w14,w3,w0,w44,w1,w9],[w2,w10,w3,w22,w4,w9],[w2,w21,w3,w22,w0,w9],[w2,w21,w0,w117,w1],[w2,w141,w3,w22,w4,w1],[w2,w3,w22,w48,w4,w9],[w2,w3,w90,w0,w4,w9],[w103,w2,w3,w0,w4,w154],[w36,w2,w3,w155,w4,w1],[w15,w232,w14,w3,w0,w1],[w15,w24,w2,w3,w41,w1],[w15,w24,w2,w3,w102,w1],[w15,w75,w2,w3,w4,w1],[w15,w142,w2,w3,w0],[w15,w233,w14,w3,w0,w1],[w15,w130,w3,w0,w4,w1],[w15,w92,w3,w0,w4,w1],[w15,w193,w3,w0,w4,w1],[w15,w2,w3,w155,w0,w4],[w15,w2,w3,w41,w4,w1],[w15,w2,w3,w0,w168,w1],[w232,w14,w3,w0,w1,w9],[w95,w34,w3,w0,w4,w1],[w95,w131,w3,w0,w4,w1],[w95,w19,w3,w0,w4,w1],[w95,w87,w3,w0,w4,w1],[w95,w3,w22,w0,w4,w1],[w95,w3,w0,w4,w172,w1],[w95,w3,w0,w4,w99,w1],[w95,w3,w0,w1,w9],[w24,w143,w2,w3,w0,w1],[w173,w87,w2,w0,w4,w1],[w173,w2,w3,w0,w1,w9],[w188,w2,w3,w0,w4,w1],[w34,w14,w114,w0,w4,w1],[w34,w2,w3,w0,w185,w1],[w131,w14,w3,w0,w4,w1],[w131,w2,w3,w0,w4,w9],[w46,w143,w2,w3,w22,w0],[w46,w143,w2,w3,w0],[w46,w75,w2,w3,w4,w1],[w46,w130,w3,w0,w4,w1],[w46,w92,w3,w0,w4,w1],[w46,w2,w3,w22,w0,w144],[w46,w2,w3,w90,w0,w4],[w187,w2,w3,w0,w4],[w187,w2,w3,w0,w1],[w194,w14,w22,w0,w4,w1],[w194,w14,w0,w4,w1],[w52,w2,w3,w22,w4,w1],[w143,w14,w3,w0,w4,w1],[w115,w14,w3,w4,w1,w9],[w115,w94,w3,w4,w1],[w115,w2,w54,w3,w4,w1],[w115,w2,w54,w4,w1],[w286,w14,w3,w0,w4,w1],[w19,w94,w3,w0,w4,w1],[w19,w2,w54,w0,w4,w1],[w19,w2,w3,w91,w4,w1],[w19,w2,w3,w4,w1,w169],[w75,w66,w2,w56,w4,w1],[w75,w156,w2,w3,w4,w1],[w75,w14,w3,w4,w1],[w75,w2,w56,w4,w1,w55],[w75,w2,w3,w155,w4,w1],[w75,w2,w3,w44,w4,w1],[w75,w2,w3,w4,w157,w1],[w75,w2,w3,w4,w1,w9],[w156,w14,w3,w0,w4,w1],[w156,w2,w3,w234,w4,w1],[w87,w94,w3,w0,w4,w1],[w87,w2,w3,w48,w4,w1],[w82,w14,w0,w4,w1,w9],[w82,w94,w3,w0,w4,w1],[w82,w94,w0,w4,w1],[w82,w2,w3,w48,w4,w1],[w82,w2,w22,w0,w4,w9],[w82,w2,w48,w0,w4,w1],[w82,w2,w48,w4,w1],[w190,w2,w0,w4,w1],[0x3333ff003333ff00,w2,w3,w0,w4,w1],[w226,w2,w0,w4,w1],[w142,w14,w3,w0,w4,w1],[w142,w2,w3,w22,w0,w4],[w233,w14,w3,w0,w1,w9],[w14,w114,w0,w4,w1],[w14,w54,w0,w4,w1],[w14,w54,w0,w4,w1,w9],[w14,w3,w287,w0,w4,w1],[w14,w3,w41,w4,w1],[w14,w3,w90,w0,w4,w1],[w14,w3,w48,w0,w4,w1],[w14,w3,w48,w4,w1],[w14,w3,w48,w4,w1,w9],[w14,w3,w0,w91,w4,w1],[w14,w3,w0,w185,w4,w1],[w14,w3,w0,w4,w229,w1],[w14,w3,w0,w4,w167,w1],[w14,w3,w0,w4,w154,w1],[w14,w3,w0,w4,w118,w1],[w14,w3,w0,w4,w157,w1],[w14,w3,w0,w4,w144,w1],[w14,w3,w0,w4,w1,w106],[w14,w3,w0,w4,w1,w153],[w14,w3,w0,w4,w1,w152],[w14,w3,w0,w4,w1,w169],[w130,w3,w0,w44,w4,w1],[w130,w3,w0,w4,w1,w9],[w92,w3,w0,w44,w4,w1],[w92,w3,w0,w4,w1,w9],[w193,w3,w0,w44,w4,w1],[w94,w54,w0,w4,w1],[w94,w3,w22,w0,w4,w1],[w94,w3,w22,w0,w4,w9],[w94,w3,w48,w0,w4,w1],[w94,w3,w48,w4,w1],[w2,w21,w3,w0,w144,w1],[w2,w56,w3,w48,w4,w1],[w2,w56,w3,w0,w4,w154],[w2,w56,w3,w0,w4,w153],[w2,w54,w3,w48,w4,w1],[w2,w54,w22,w0,w4,w1],[w2,w54,w22,w0,w4,w9],[w2,w54,w48,w0,w4,w1],[w2,w54,w48,w4,w1],[w2,w3,0xccccff00ccccff00,w0,w4,w1],[w2,w3,w155,w32,w4,w1],[w2,w3,w155,w0,w44,w4],[w2,w3,w41,w44,w4,w1],[w2,w3,w41,w4,w118,w1],[w2,w3,w41,w4,w1,w106],[w2,w3,w22,w0,w4,w152],[w2,w3,w0,w44,w117,w1],[w2,w3,w0,w44,w157,w1],[w2,w3,w0,w44,w144,w1],[w2,w3,w0,w4,0xffcc00ccffcc00cc,w1],[w2,w3,w0,w118,w117,w1],[w2,w3,w0,w118,w1,w9],[w2,w3,w102,w4,w118,w1],[w2,w3,w102,w4,w1,w106],[w2,w3,w234,w4,w157,w1],[w15,w188,w2,w3,w0,w1],[w15,w129,w2,w3,w4,w1],[w15,0x8888aa888888aa88,w3,w0,w4,w1],[w170,w3,w0,w4,w118,w1],[w170,w3,w0,w4,w1],[0xaa88aa00aa88aa,w3,w0,w4,w1],[0xaaa0aa00aaa0aa,w3,w0,w4,w1],[w95,w3,0xf0505050f0505050,w0,w4,w1],[w24,w188,w2,w3,w0,w1],[w166,w2,w3,w0,w4,w1],[0xf0ccfc00f0ccfc,w2,w3,w0,w4,w1],[0xaaaaaaa0aaaaaaa,w3,w0,w4,w1],[0xc0c0ccc0c0c0ccc,w2,w3,w48,w4,w1],[0xccccccc0ccccccc,w2,w0,w4,w1],[w189,w2,w3,w0,w4,w9],[w288,w2,w3,w41,w4,w1],[w288,w2,w3,w0,w4,w1],[0x22aaaaaa22aaaaaa,w3,w0,w4,w1],[0x303030f0303030f0,w2,w54,w0,w4,w1],[w129,w2,w3,w4,w1],[w75,w2,w3,0xcf000f00cf000f00,w4,w1],[w75,w2,w3,w4,0xff30fff0ff30fff0,w1],[w272,w2,w3,w0,w4,w1],[0x30f0f0f030f0f0f0,w2,w3,w4,w1],[w82,w191,w0,w4,w1,w9],[w190,w2,w56,w0,w4,w1],[w289,w2,w3,w0,w4,w1],[0x444444cc444444cc,w3,w0,w4,w1],[0x7070f0f07070f0f0,w14,w3,w4,w1],[0x7700ff007700ff00,w14,w3,w0,w4,w1],[w230,w3,w0,w4,w1,w9],[w283,w14,w3,w0,w4,w1],[w116,w54,w0,w4,w1],[w116,w54,w0,w4,w1,w9],[w14,w3,0xf070f070f070f070,w4,w1],[w14,w3,w0,0xff007700ff007700,w4,w1],[w14,w3,w0,w4,0xff00ff88ff00ff88,w1],[w14,w3,w0,w4,0xff770000ff770000,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Znj : Zp true ZN 5 Zhk := Zf (nl := 46) (nx := ZjR) (Zb Zcu 406 [0x49481f441148c411,0x90e47c536342d4b3,0xc0d8c001bd120f34,0x38c4ec1dc44d3d08,0x305365d10e48c9c3,0xd14b144bcac7c343,0x30f116550e14d9c3,0x4cbfdc0040f55f11,0xbf991f4472fcdfc4,0x1b370f060f050f31,0x39c075e080f9c1b3,0xa3d1e0dbf5d0044,0x5d112ba1f0e464d0,0xeabcdddd16d2bc4b,0xea90feded66d2bc0,0xa0f0e3b1f1336960,0x6053613231732332,0x3b3b17d47c305b0f,0x8d50057c65067c5,0x618d5067d5c0f62e,0x1711c1f0e6005d0f,0x2e31e482f00dc401,0xc4b4b34336dad49d,0x949419417dade0fa,0xb491f0f3494b3494,0x349941b0f1343344,0xacdd01f8d0e34171,0xd11f6ad6ac7170b6,0x13232100663621fe,0xf10f460f2d350f41,0xf4d1f32355322d31,0x30033ec31f33ec10,0xe320f22340f1e01e,0xe381f30f11f01f1,0xc1e3e1f1320e3600,0x225e31a0f11d0f47,0xc9d33cd42e0f49d9,0x4992290f21f7]) Zbi ZjQ ZjS rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def Zhl : List (List Nat) := [[w14,w3,w0,w4,0xff88ff00ff88ff00,w1],[w14,w3,w0,w4,w1,0xffff0088ffff0088],[w14,w3,w0,w4,w1,0xffff8800ffff8800],[w191,w3,w0,w4,w1,w9],[0xaa888888aa888888,w3,w0,w44,w4,w1],[0xaa88aa00aa88aa00,w3,w0,w4,w1],[0xaaaa8800aaaa8800,w3,w0,w4,w1],[0xaaaaa000aaaaa000,w3,w0,w4,w1],[0xaaaaaa0aaaaaaa0a,w3,w0,w4,w1],[0xaaaaaa22aaaaaa22,w3,w0,w4,w1],[w2,w56,w0,w4,0xffcc3300ffcc3300,w1],[w2,0xcccccc0ccccccc0c,w0,w4,w1],[w2,w3,0xccfc00f0ccfc00f0,w0,w4,w1],[w2,w3,0xcf0f0000cf0f0000,w0,w4,w1],[w2,w3,w227,w0,w4,w1],[w2,w3,w290,w4,w1],[w2,w3,w290,w117,w1],[w2,w3,w41,w4,w1,0xfffff030fffff030],[w2,w3,0xf030f0f0f030f0f0,w4,w1],[w2,w3,w284,w4,w1],[w2,w3,w48,0xfcfcfcccfcfcfccc,w4,w1],[w2,w3,w273,w4,w1],[w2,w3,w0,0xf0fc00ccf0fc00cc,w4,w1],[w2,w3,w0,0xf3330000f3330000,w4,w1],[w2,w3,w0,0xfcccf000fcccf000,w4,w1],[w2,w3,w0,0xfcf0cc00fcf0cc00,w4,w1],[w2,w3,w0,w4,w291,w1],[w2,w3,w0,w4,0xff303030ff303030,w1],[w2,w3,w0,w4,0xff3f0000ff3f0000,w1],[w171,w3,w0,w44,w4,w1],[w171,w3,w0,w4,w1],[w3,w0,w44,w4,0xff888888ff888888,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Znk : Zp true ZN 5 Zhl := Zf (nl := 46) (nx := ZjR) (Zb Zcu 67 [0x341c0f13431f1f99,0x49313311e3006e,0xf0f332311553e1bd,0x2231334133602f6,0x30d370f1b1b94194,0x90d80f5e]) Zbi ZjQ ZjS rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def ZgI : List (List Nat) := (Zhk ++ Zhl)
set_option maxRecDepth 16384 in
lemma Zst : Zp true ZN 5 ZgI := (ZhV Znj Znk)
def Zsu := Zd ZgI
set_option maxRecDepth 16384 in
lemma Zsv : 252 = ZgI.length := rfl
set_option maxRecDepth 16384 in
def ZgJ : List (List Nat) := [[w103,w2,w56,w0,w4,w1],[w36,w2,w3,w22,w4,w1],[w15,w2,w3,w0,w44,w1],[w15,w2,w3,w0,w4,w9],[w24,w2,w21,w0,w4,w1],[w34,w2,w3,w32,w4,w1],[w46,w2,w3,w0,w44,w4],[w46,w2,w3,w0,w1,w9],[w275,w2,w3,w0,w4,w1],[w228,w2,w3,w0,w4,w1],[w276,w2,w3,w0,w4,w1],[w277,w2,w3,w0,w4,w1],[w139,w2,w3,w0,w4,w1],[w278,w2,w3,w0,w4,w1],[w285,w2,w3,w0,w4,w1],[w231,w2,w3,w0,w4,w1],[w2,w223,w3,w0,w4,w1],[w2,0xc0c00000c0c00000,w3,w0,w4,w1],[w2,0xcc000000cc000000,w3,w0,w4,w1],[w2,w3,w192,w0,w4,w1],[w103,w34,w2,w3,w0,w4,w1],[w103,w87,w2,w0,w4,w1],[w103,w14,w3,w0,w4,w1],[w103,w2,w3,w22,w0,w4,w1],[w36,w24,w2,w3,w0,w4,w1],[w36,w46,w2,w3,w0,w4],[w36,w19,w2,w3,w4,w1],[w36,w14,w3,w0,w4,w1],[w36,w2,w56,w3,w0,w4,w1],[w36,w2,w3,w0,w4,w9],[w15,w24,w2,w3,w0,w4,w1],[w15,w24,w2,w3,w0,w1],[w15,w34,w2,w3,w0,w4,w1],[w15,w46,w2,w3,w0,w4],[w15,w46,w2,w3,w0,w1],[w15,w19,w2,w3,w0,w4,w1],[w15,w87,w2,w3,w0,w4,w1],[w15,w14,w3,w0,w4,w1],[w15,w2,w10,w3,w0,w4,w1],[w15,w2,w21,w3,w0,w1],[w15,w2,w56,w3,w0,w4,w1],[w15,w2,w3,w22,w0,w4,w1],[w15,w2,w3,w0,w4,w99,w1],[w24,w66,w2,w0,w4,w1],[w24,w14,w3,w0,w4,w1],[w24,w2,w3,w32,w0,w4,w1],[w24,w2,w3,w22,w0,w4,w1],[w24,w2,w3,w0,w44,w4,w1],[w24,w2,w3,w0,w1,w9],[w34,w14,w3,w0,w4,w1],[w34,w2,w21,w3,w0,w4,w1],[w34,w2,w56,w3,w0,w4,w1],[w34,w2,w3,w0,w44,w4,w1],[w46,w19,w2,w3,w0,w4,w1],[w46,w87,w2,w3,w0,w4,w1],[w46,w14,w3,w0,w4,w1],[w46,w2,w10,w3,w0,w4,w1],[w46,w2,w56,w3,w0,w4,w1],[w46,w2,w3,w22,w0,w4],[w46,w2,w3,w22,w0,w4,w1],[w19,w2,w3,w32,w4,w1],[w19,w2,w3,w0,w44,w4,w1],[w19,w2,w3,w0,w4,w1,w9],[w66,w2,w56,w0,w4,w1],[w87,w2,w21,w0,w4,w1],[w87,w2,w3,w0,w44,w4,w1],[w87,w2,w3,w0,w4,w1,w9],[w14,w21,w3,w0,w4,w1],[w14,w56,w3,w0,w4,w1],[w14,w3,w32,w0,w4,w1],[w14,w3,w22,w0,w4,w1],[w14,w3,w0,w44,w4,w1],[w14,w3,w0,w4,w1,w9],[w2,w10,w3,w22,w4,w1],[w2,w10,w3,w0,w44,w4,w1],[w2,w10,w3,w0,w4,w1,w9],[w2,w21,w56,w0,w4,w1],[w2,w21,w3,w22,w0,w4,w1],[w2,w21,w3,w0,w1,w9],[w2,w21,w0,w4,w99,w1],[w2,w56,w3,w32,w0,w4,w1],[w2,w56,w3,w22,w0,w4,w1],[w2,w56,w3,w0,w44,w4,w1],[w2,w56,w3,w0,w4,w1,w9],[w2,w56,w0,w4,w1,w55],[w2,w3,w32,w22,w4,w1],[w2,w3,w22,w0,w44,w4,w1],[w2,w3,w22,w0,w4,w1,w9],[w2,w3,w22,w0,w4,w9],[w2,w3,w0,w44,w4,w99,w1],[w2,w3,w0,w44,w4,w9],[w2,w3,w0,w44,w1,w9],[0x888800008888,w14,w3,w0,w4,w1],[w103,w2,w3,w43,w0,w4,w1],[w36,w2,w141,w3,w0,w4,w1],[w15,w2,w112,w3,w0,w4,w1],[w15,w2,w3,w165,w0,w4,w1],[w15,w2,w3,w90,w0,w4,w1],[w225,w2,w3,w0,w4,w1],[w232,w14,w3,w0,w4,w1],[w95,w3,w0,w44,w4,w1],[w95,w3,w0,w4,w1],[w24,w2,w3,w41,w0,w4,w1],[w24,w2,w3,w41,w4,w1],[w24,w2,w3,w0,w4,w118,w1],[w24,w2,w3,w0,w4,w1,w106],[w24,w2,w3,w102,w4,w1],[w173,w2,w3,w0,w44,w4,w1],[w173,w2,w3,w0,w4,w1],[w34,w2,w114,w3,w0,w4,w1],[w34,w2,w3,w0,w4,w154,w1],[w34,w2,w3,w0,w4,w1,w153],[w131,w2,w3,w0,w44,w4,w1],[w131,w2,w3,w0,w4,w1],[w279,w2,w3,w0,w4,w1],[w194,w2,w3,w22,w0,w4,w1],[w194,w2,w3,w0,w4,w1],[w52,w2,w3,w32,w0,w4,w1],[w52,w2,w3,w0,w4,w1],[w143,w2,w3,w22,w0,w4,w1],[w143,w2,w3,w0,w4,w1],[w115,w2,w3,w4,w1,w9],[w286,w2,w3,w0,w4,w1],[w75,w2,w56,w3,w0,w4,w1],[w75,w2,w56,w3,w4,w1],[w75,w2,w3,w0,w4,w1],[w75,w2,w3,w4,w1],[w110,w2,w21,w3,w0,w4,w1],[w110,w2,w3,w0,w4,w1],[w156,w2,w56,w3,w0,w4,w1],[w156,w2,w3,w0,w4,w1],[w82,w2,w3,w0,w4,w1,w9],[w82,w2,w0,w4,w1],[w82,w2,w0,w4,w1,w9],[w142,w2,w3,w0,w4,w1],[w233,w14,w3,w0,w4,w1],[0x8888000088880000,w14,w3,w0,w4,w1],[w130,w3,w0,w4,w1],[w174,w3,w0,w4,w1],[w92,w3,w0,w4,w1],[w193,w3,w0,w4,w1],[w235,w3,w0,w4,w1],[w94,w3,w0,w4,w1],[w94,w3,w0,w4,w1,w9],[w2,0xcc00cccccc00cccc,w3,w0,w4,w1],[w2,w195,w3,w0,w4,w1],[w2,w195,w3,w0,w1],[w2,w114,w3,w0,w4,w1],[w2,w56,w3,w0,w4,w157,w1],[w2,w56,w3,w234,w4,w1],[w2,w112,w3,w0,w4,w1],[w2,w141,w3,w0,w4,w1],[w2,w54,w3,w0,w4,w1],[w2,w54,w3,w0,w4,w1,w9],[w2,w54,w0,w4,w1],[w2,w54,w0,w4,w1,w9],[w2,w3,0xccff0000ccff0000,w0,w4,w1],[w2,w3,w113,w0,w4,w1],[w2,w3,w155,w0,w4,w1],[w2,w3,w287,w0,w4,w1],[w2,w3,w41,w0,w4,w1],[w2,w3,w41,w4,w1],[w2,w3,w22,w0,w4,w144,w1],[w2,w3,w90,w0,w4,w1],[w2,w3,w43,w0,w4,w1],[w2,w3,w63,w4,w1],[w2,w3,w48,w0,w4,w1],[w2,w3,w48,w0,w4,w1,w9],[w2,w3,w48,w4,w1],[w2,w3,w48,w4,w1,w9],[w2,w3,w0,w44,w4,w172,w1],[w2,w3,w0,w91,w4,w1],[w2,w3,w0,w185,w4,w1],[w2,w3,w0,w280,w4,w1],[w2,w3,w0,w4,w229,w1],[w2,w3,w0,w4,w167,w1],[w2,w3,w0,w4,w154,w1],[w2,w3,w0,w4,w168,w1],[w2,w3,w0,w4,w118,w1],[w2,w3,w0,w4,w117,w1],[w2,w3,w0,w4,w236,w1],[w2,w3,w0,w4,w157,w1],[w2,w3,w0,w4,w144,w1],[w2,w3,w0,w4,w1,w106],[w2,w3,w0,w4,w1,w153],[w2,w3,w0,w4,w1,w57],[w2,w3,w0,w4,w1,w281],[w2,w3,w0,w4,w1,w152],[w2,w3,w0,w4,w1,w169],[w2,w3,w0,w117,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsw : Zp true ZN 6 ZgJ := Zf (nl := 252) (nx := Zsu) (Zb Zcu 2552 [0xa1f0e610e31e00e1,0x11e01e167c1e00e1,0xe031f0cd01e68c00,0xe502e69c11e032f0,0xc004e12e02e50e14,0xaaac0010012b2bb,0x6ec12e00ea00e0f0,0xbf33440e32e0dc2e,0xfbf730e1333b33e,0xcf66440e6331e,0xd1e04b771cf300e1,0xd1d1e12e0774e360,0xe600e31e07114e31,0x75b62d0e00e73112,0x1d0e54c4c4e30e07,0xf730e15e3112cf1d,0xea5d550e3cc0e53c,0xea3d8b550e73112,0x6e300111e00e16e3,0x40e31142f5530c0c,0x5cf730e14e34cf33,0xcf2b2b41e2b6d3e0,0xe01e77cf03101006,0xa2f092f5538cf32,0xe15e32e11e065f1,0x140e35e285f375f3,0xb0e07d71309cf300,0x6bacf9d1d1d10e06,0x195f7173e20c778d,0x7c5e28dad11b2f6e,0x7c5e2b5f0da5f2d1,0x5e00b07119dbd0e1,0x1e07d0ad0b2e6bd1,0x50d2f5bc2f000b0b,0xfcfc5511bcf2bf,0xfc10f90f5df2fe2f,0xf1e013f003f008b,0x623f0081f81f0aa6,0xf50f6620f0e05d1e,0xf7b1770ccf181f81,0xe6c5f53f0043f33,0x3344950f0001f63f,0x9c1b8cd5f112d344,0xf40f83f73f7b7b9b,0x311320f60f9c8c10,0x55f1e01100110071,0x93f1e0fc055f40f,0xb05d0a3f5b00e5f0,0x5fcfcb3ff5f0b000,0xe15e32e02e506f15,0x36f326f34416f130,0xcf371110fa0f44e3,0x8bd0fc3f5317173d,0x82f82ffc34f5f46f,0xfa0f11e556f2e500,0xfc557dd0f511e582,0xe1bc66f1d3f6e25,0x3bf3bf86f0d76f3d,0x96f3135ecf31e1bc,0x11501e3f25b71a6f,0xfa0e03018df3fbb7,0xd3443344950f0504,0xbb1bac9becb6f113,0xf60fecac9d21fbb,0xe06c6c3f0f31132,0x11001e6b0514f6b,0xbf0f0ec6f21f0bdc,0x44f034f24f0e06,0x72e1dc0050e00e6b,0x74e2d6f11550e14c,0x1fcf1f6f1b7e6f17,0x17f4b7154f407f00,0x7f427f821df00105,0x2e0421df1e17ad13,0xb1f0102e10047f22,0xc157f1b3e00e30e1,0x674f164f4067f31c,0xc0f0487fe5f0577f,0x3a7f32e18e3197f1,0x40f70f40e31e1b7f,0x3d7f3c7f130e19e3,0xbcbe2330e4344e7f,0xc1108f2df7f6d0e1,0x194f84fae21d1f1b,0x1a4f3d18f6d17c0e,0x21fc1f17c0e1d1f1,0x11f94931df491b1b,0xc1b4f16d4343430f,0xc8c91fe1fbbac7b8,0xf80f9c4f28f4b4ba,0xf70f4211df494b0,0xf458f43448f38f3a,0xd188f78f68fbdc1,0xbec9c91fe1f198f1,0xe10e76e29c7becb,0x34f0ff1f10e71177,0x1f1311d1d3431313,0xe00e35e03b3317f,0x8f1773331df30011,0x2f72f02f0c8fb8fa,0x15e050e072f70f7,0x306f101e12e002f1,0x2e17103231df3003,0x8f1313d8f8b34317,0xc5f50f8f0b43310e,0xdf1119f1e109f130,0xe2bd1f3e065f1d01,0xe075e04b7711d4f1,0xb6b8b8be4f200110,0x49f239f6b71029f6,0x2e12fc1fdc1705b1,0xf02f0bf1f12f59f,0x1df5b1e079f69fd,0xf4dc6b1e0b52f002,0xaae1fc2f1b89ff4,0x91f0003f3e005f3e,0x5e025f0e015f01e6,0x91e2cbcb0e90023f,0xe92e4711df9811df,0x716a1f0013310e41,0x30e0fc04bf5b0017,0xe232f001fc0065bf,0xabab0e9007e23e09,0x1df944611df292e2,0x440e91e2911df9b1,0x31df11f83fc4f449,0xf41f00335f00e1b7,0xe330f33e0cd0e045,0x6bf41f41f3831df0,0x1f41f30e1b30e1b0,0x64f00303f4f054f4,0x41f00e4f0e3f41f0,0x4e311310cd015f00,0x552e3a9f399f31e1,0x134330a9fb9f0f2f,0xc55cc3399fc9f5fc,0x9f3c9f0e54c14e3f,0xb11fe2f550e31e1b,0x30f3331f0331bf11,0x1301107111e340e3,0x4f3007bf7bf33cc1,0x500d3f55131f25f7,0xbe0f0045f2b18b1e,0xe6b0e8b0e03112e2,0x8b70778b2bb4f8b0,0x1e11e0be2e0f05f,0xe14e30e784f1010,0x1332e194f3e20553,0x4c4c3115e32e2b0e,0xdf1e3131df0031e1,0x51d4f1e01e1f20,0x31e51f34f0e70b0b,0xa4f15e01e5b36c6c,0x4f1e077c3f00e51f,0xf2e698f4b4b0e0b4,0xf9f0e9f5021e6d9,0xc6c31e62f5e01010,0x762f08f2e02e6b36,0xf6e32e13142f42f7,0x19f147f3111af30a,0x17be20550e75e233,0xf731131e0c171717,0x2af711801df7901d,0x131313139e0cc7f3,0x233114fa3ff8fd8f,0x721df0070e10e05e,0x31af3af0051e03e2,0x711036c6c31efd0e,0xf600330efde7f3e0,0x44af658f305d11d,0xe018fe215af004d5,0x63b3b4d05c01df61,0x7af079f41e66af1e,0xe61f5e0101008af0,0x2f14e011736c6c31,0x8f330e61fb7f42f4,0xe2dbdb0e993f2e0b,0x1e4311df9c11df93,0xb0e973f28f0e40e9,0xdf9011df292e2ebe,0xe493e2111df9a11,0xf77f57f14fe24499,0xfe21e014fe204f63,0xe2f3f33f17ff6f14,0x14fe25b3f589f14f,0x3f01df0e3b0f31e0,0xfdddd31e62eadddd,0x55087f003055027,0x2e680f1e0dd0039f,0xaf04af009af03504,0xdd00baf0aaf059f6,0xbe07116e35e0d9f0,0xe21e04e12e002fe2,0x366f3e39e11e008f,0xe1e01df0034e12e,0x330330afcaf43133,0xf3caf30c10e35e21,0x730e19e30e13113a,0x100fdfd110701df,0xc6c1e3930df5e21e,0x1e05e105530c0c36,0x8f33e3bb0f331a1f,0x115517110e32e3b4,0x3055037feded3100,0x3b3638f680fc0f00,0x3e9fdaf4d0e50150,0xdfeded3de3b411df,0x550c0f0030550601,0x511df1e0ed0049f0,0x104d502e3b9af2e6,0xed00faf0eaf069f,0x113e0de25e0f9f,0x2fe20012e000fe2,0xd6f1105500c0c2af,0xbb6f53f07fb2f1e1,0xe28e01e76b1313e2,0x1df0070e10e700f,0xe4c16f3171715574,0x557131315531313d,0x46f301df7b21df71,0xb24f1770775d2f5,0x5b77315e2bd5f0b,0x32f1e00b0b2e5b0e,0x1e10550e0be213f,0xe2b68f1e014fe21e,0xb551e70b0b77317,0xf0b00705505b5b0e,0x2f100b7afeaf4baa,0x7de4b88f4b0b0e05,0xf05507001dfe21df,0xb007055097f0009,0x2e4bbaf2e678f1e0,0xf05af00faf0daf50,0x5f45e00e0b052f8a,0x2fb5f3001be11df3,0x31395f8b48bf03e2,0x5f3e0114e02e8b00,0x30e00f9bf03e00f8,0x92f00710e030031,0x5f3e02e10e09e45e,0x550500550e34ea7,0xe6b005532eaa5f6e,0x13134e71f86f5e02,0xb5b3e8b1e0a2fa6f,0xe14c510e5ae21e55,0xf51d1d431df43f53,0xeccbbfabf3ecc36,0xbf10171733131e0,0xe590f56f5590f01,0x5e10e52e1b1f08e4,0x1f567f4e1921df5,0x509e1003e4300cc5,0xaf11df2ead7f2e50,0x700553b530e5341e,0x18f10015e8f33155,0x70e5715535c8f4ea,0xb0b529f551e0b4b5,0xe34e626f5b5b0,0x6f4e676f5e010071,0xfe25e03e5b100309,0xe00e1007e45e000,0x21df2e6a7f5e06e1,0x1003b030e0341e60,0x100d21df070a8f0,0x6121df0e6f7f5e01,0xe071003e6f0b41e,0x5fe45e01e0b4b07,0xbf5e1a21df6e1b1f,0x501f50]) Zbi Zst Zsv rfl (by decide +kernel)
def Zsx := Zd ZgJ
set_option maxRecDepth 16384 in
lemma Zsy : 190 = ZgJ.length := rfl
set_option maxRecDepth 16384 in
def ZgK : List (List Nat) := [[w103,w2,w3,w0,w4,w1],[w36,w2,w3,w0,w4,w1],[w15,w2,w3,w0,w4,w1],[w24,w2,w3,w0,w4,w1],[w34,w2,w3,w0,w4,w1],[w46,w2,w3,w0,w4,w1],[w19,w2,w3,w0,w4,w1],[w66,w2,w3,w0,w4,w1],[w87,w2,w3,w0,w4,w1],[w14,w3,w0,w4,w1],[w2,w10,w3,w0,w4,w1],[w2,w21,w3,w0,w4,w1],[w2,w56,w3,w0,w4,w1],[w2,w3,w32,w0,w4,w1],[w2,w3,w22,w0,w4,w1],[w2,w3,w0,w44,w4,w1],[w2,w3,w0,w4,w99,w1],[w2,w3,w0,w4,w1,w55],[w2,w3,w0,w4,w1,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsz : Zp true ZN 7 ZgK := Zf (nl := 190) (nx := Zsx) (Zb Zcu 808 [0xf1e13d3cb7c35eeb,0x2d3e8f04d3eafd9,0x1e1deeb60f1e4a8f,0xf1050f1e17c31313,0x5e1c1e010020f131,0x88c789fe9f1e13d0,0xe299f05d029f06d0,0x1001f2e8de1c11f1,0xc2e811d1d30f140f,0x7b90f00a0f002e88,0x7ff9f10108f4d05e,0xc069f27f1e5b6d01,0xe7b70f7b9bbc01b9,0x1f0b0f5b5bd1f00f,0xe1f0e0fd0ff1fc,0xb0091f021f5b080f,0xdbc0ff0f0bc09c05,0x88d8f17d3abac35e,0xe1daf96fc7f1af11,0x19f2d34bf2af8d30,0xc31e1dedbb1f456f,0x55a1f131302f1e1a,0xa2f532f140f152f1,0xe17d55e2c5e0fd0f,0x9d51e8ec757fe7f1,0x2f5f3af5d55bf87f,0x15583f1e1de2cb2f,0x2f6e8ec7131f1f2f,0x5108d55ebb521f5e,0xa6f01e6b9d576f01,0xb73fbb1bdc09b0d0,0x550a3f6b6b63fdeb,0x53f055093f0033f0,0xd0dc06b90f00b3f,0xf2e45c2e4c0ff0f0,0xe1c8f0e10bf6e186,0xf12fe209f0e1abf0,0xfc4f43f101f5e1d2,0xa5f2e4ab2e4a3fb0,0xaf0e1bbf0e1abae1,0x9e1e3f102f0cfe4b,0xe175f2e4ab2e41e0,0xf7fa7f1e16bfb9fc,0xf7e145f07fe4cb11,0x3f80f64f54f5e150,0x495f4b5f1e20e5c9,0xf6ce4f2e298f485f,0x4f6c60f6c35f6cb1,0x3f111f115f1b2f1f,0xd0ffe273f70f74fc,0x3d0e1bd0e17d0e1a,0x3fc2f1e125f04fe1,0xabe4f6eab63fd1fd,0x48f1e1ad3dbac3de,0x4d39bf0cd30e138f,0x311ac334f3e178f0,0xf183f1045f10092f,0xb0c1f005f00100b4,0x3eb7c3decb35f6ec,0xb8fb7f1188f6f1bd,0x3caf77fcd366f28f,0x192f34e116fb6f8d,0xc7c324f6c6ce3f13,0xf114f1f2f144f6c6,0x233fe1ff3f04f130,0x9f11ad006fe3cf4f,0xf10d2f0e81e17af7,0x1e8ec710044f1a1,0xe806f06d08bf010f,0x21e01e813f0e8ec1,0xaf11bd708fefb15f,0xb4f1e825f0e15af6,0x8c7120f114f152f1,0xaf9d72bf49f10f78,0x18c5e813f1e865f8,0x53f91f84f23f03f1,0xfe6fde1bc3f1bb3f,0x43f8b8bc2f7e1b47,0x10f8f0af1a9fcd0,0x54f0004f032f94f,0xb8b58f97f8b8b10f,0x8b0003f0e2f8b08,0xa4fd4f0bbdc07b9c,0xe436f01fe4dc09c0,0xdb0afe134f7e4ab4,0xe1c9f15f1f594f1,0x4e4d7f05fe41137f,0xfaf00fe124f7e1ab,0x4af2e167f2e084e1,0xf02fe9b74f9b1eb1,0xb0bd3f5e9b18f26,0xf3f0a2f5505f0c4f,0x9faaf9af39f64f00,0x68f88f1d5f2d0105,0xba0f0084f23f0550,0xb0b07f46fe5fd6f0,0xd4f08c5f0b0b5d00,0xb00dbb00d0bc0a4f,3015]) Zbi Zsw Zsy rfl (by decide +kernel)
def ZsA := Zd ZgK
set_option maxRecDepth 16384 in
lemma ZsB : 19 = ZgK.length := rfl
set_option maxRecDepth 16384 in
def ZgL : List (List Nat) := [[w2,w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsC : Zp true ZN 8 ZgL := Zf (nl := 19) (nx := ZsA) (Zb Zcu 28 [0x4ddc883dde5c5d5c,0x7d2d7cbd6d0dbcad,0x9ccd9d88c88d8ac8,236]) Zbi Zsz ZsB rfl (by decide +kernel)
def ZzB := Zd ZgL
set_option maxRecDepth 16384 in
lemma ZzC : 1 = ZgL.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyp : ZP true ZZ ZN 9 := Zs Zaf ZsC (by decide +kernel)

def ZbU : Nat := 1799215504984381688
def Zda : List Nat := [0,1,2,3]
def ZpN : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
lemma ZdU : Zu ZbU Zda ZpN = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZsD : Zc true Zda ZbU (65280,5,[0,1,2],false) := Zi (w := 8) ZdU Zdp Zjg (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZkK : List ZD := [(65280,5,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoN : ∀ p ∈ ZkK, Zc true Zda ZbU p := by
  intro p hp
  simp only [ZkK, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZsD
set_option maxRecDepth 16384 in
def Zyq : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Ziu : ZJ := (Zyq.map (ZM true ZkK),[],[[]],[3,4,5,6,7,11,12],[0,1,2,8,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwJ : ZG true Zda ZbU Ziu := ZA (Zt ZoN (by decide +kernel)) (by decide +kernel)
def ZwK : List Nat := [8,16,32,64,128,2048,4096]
def ZwL : List Nat := [1,2,4,256,512,1024,8192,16384,32768]
def ZsE := Zd Ziu.cuts
def ZsF := Zd (Ziu.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsG : ZH true Zda ZbU ZpN Ziu 1 1 511 7 9 512 18049651735527937 9223372036854775807 ZwK ZwL ZsE ZsF := Zv ZdU ZwJ (by decide +kernel)
set_option maxRecDepth 16384 in
def Zyr : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgM : List (List Nat) := [[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsH : Zp true ZbU 5 ZgM := Zf (nl := 0) (nx := []) (Zb Zyr 2 [36832]) ZsG (Zr true ZbU 4) rfl rfl (by decide +kernel)
def ZzD := Zd ZgM
set_option maxRecDepth 16384 in
lemma ZzE : 1 = ZgM.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpO : ZP true Zda ZbU 6 := Zs ZdU ZsH (by decide +kernel)

def Zak : Nat := 10002770683417918192
def ZaI : List Nat := [0,1,2,3,4]
def ZpP : List (Nat × Nat × Nat) := [(0,8,9),(1,21,23),(2,0,4),(3,1,9),(4,5,21)]
set_option maxHeartbeats 0 in
lemma Zbb : Zu Zak ZaI ZpP = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZsI : Zc true ZaI Zak (4294901760,6,[0,1,2,3],false) := Zi (w := 16) Zbb Zji ZuM (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZsJ : Zc true ZaI Zak (858993459,6,[0,3,2,4],false) := Zi (w := 0) Zbb ZdU ZpO (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZsK : Zc true ZaI Zak (3435973836,4,[0,2,3,4],false) := Zi (w := 2) Zbb ZdS ZkE (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZsL : Zc true ZaI Zak (572662306,3,[3,2,4],false) := Zi (w := 1) Zbb Zaq Zav (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZsM : Zc true ZaI Zak (4042260480,3,[3,0,1],true) := Zi (w := 20) Zbb Zaq Zav (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZsN : Zc true ZaI Zak (855651072,3,[0,2,4],false) := Zi (w := 8) Zbb Zaq Zav (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZsO : Zc true ZaI Zak (2863267840,3,[1,3,2],false) := Zi (w := 17) Zbb ZaR Zbh (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZsP : Zc true ZaI Zak (858980352,5,[0,3,2],false) := Zi (w := 16) Zbb Zdp Zjg (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZkL : List ZD := [(4294901760,6,[0,1,2,3],false),(858993459,6,[0,3,2,4],false),(3435973836,4,[0,2,3,4],false),(572662306,3,[3,2,4],false),(4042260480,3,[3,0,1],true),(855651072,3,[0,2,4],false),(2863267840,3,[1,3,2],false),(858980352,5,[0,3,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoO : ∀ p ∈ ZkL, Zc true ZaI Zak p := by
  intro p hp
  simp only [ZkL, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ZsI
  · exact ZsJ
  · exact ZsK
  · exact ZsL
  · exact ZsM
  · exact ZsN
  · exact ZsO
  · exact ZsP
set_option maxRecDepth 16384 in
def Zys : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[(2,0,1)]),(0,[(3,1,2)]),(0,[]),(1,[]),(2,[]),(0,[(3,1,2),(2,0,4)]),(0,[(2,0,1),(2,2,4)]),(0,[(2,0,1),(0,2,4)]),(3,[]),(0,[(0,0,3),(2,0,1)]),(0,[(3,0,3),(2,0,1)]),(0,[(2,0,1),(3,0,3)]),(1,[(0,2,3)]),(4,[]),(0,[(2,0,2)]),(1,[(0,0,2)]),(1,[(0,0,2),(2,1,4)]),(1,[(0,0,2),(1,1,4)]),(5,[]),(0,[(0,0,2),(1,3,4)]),(0,[(0,0,2),(2,3,4)]),(0,[(0,0,2)]),(1,[(2,0,2),(2,3,4)]),(1,[(2,0,2)]),(0,[(3,0,2),(1,1,4)]),(0,[(3,0,2)]),(0,[(0,0,3)]),(1,[(0,0,1)]),(0,[(1,0,3),(3,1,4)]),(0,[(1,0,3)]),(6,[]),(0,[(2,0,3)]),(0,[(0,0,1),(0,2,4)]),(1,[(2,2,3)]),(0,[(2,2,3),(3,1,2)]),(1,[(0,1,2)]),(1,[(0,1,2),(2,0,4)]),(0,[(0,2,3)]),(0,[(2,2,3)]),(1,[(2,1,2),(2,3,4)]),(1,[(2,1,2)]),(7,[])]
set_option maxRecDepth 16384 in
def Ziv : ZJ := (Zys.map (ZM true ZkL),[],[[]],[4,5,6,7,9,11,12,13,14,15,20,22,23,25,27,31],[0,1,2,3,8,10,16,17,18,19,21,24,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwM : ZG true ZaI Zak Ziv := ZA (Zt ZoO (by decide +kernel)) (by decide +kernel)
def ZwN : List Nat := [16,32,64,128,512,2048,4096,8192,16384,32768,1048576,4194304,8388608,33554432,134217728,2147483648]
def ZwO : List Nat := [1,2,4,8,256,1024,65536,131072,262144,524288,2097152,16777216,67108864,268435456,536870912,1073741824]
def ZsQ := Zd Ziv.cuts
def ZsR := Zd (Ziv.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zcb : ZH true ZaI Zak ZpP Ziv 43 43 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) ZwN ZwO ZsQ ZsR := Zv Zbb ZwM (by decide +kernel)
set_option maxRecDepth 16384 in
def ZdV : List (List Nat) := [[14,9,19,5,13,42,4,1,31,2,16,3,27,43,44,17],[45,6,28,30,46,38,22,32,36,47,48,10,39,26,50,49],[51,52,54,53,55,7,8,56,57,24,15,41,61,81,64,63],[66,60,79,62,65,74,72,70,69,77,78,71,80,76,75,73],[59,58,67,68,18,82,84,85,86,83,29,21,25,35,11,101],[94,100,98,89,90,88,91,102,92,95,96,99,93,87,20,97],[0,34,33,12,37,40,23,110,105,121,113,114,103,122,112,123],[124,108,125,104,120,109,115,116,117,111,118,106,107,119]]
set_option maxRecDepth 16384 in
def ZgN : List (List Nat) := [[w42,w292,w0,w1],[w92,w0,w30,w1],[0x7520752075207520,w0,w4,w1],[w92,w0,w4,w196],[0x7530000075300000,w2,w0,w4],[0x7577000075770000,w2,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsS : Zp true Zak 3 ZgN := Zf (nl := 0) (nx := []) (Zb ZdV 0 []) Zcb (Zr true Zak 2) rfl rfl (by decide +kernel)
def ZsT := Zd ZgN
set_option maxRecDepth 16384 in
lemma ZsU : 6 = ZgN.length := rfl
set_option maxRecDepth 16384 in
def ZgO : List (List Nat) := [[w145,w100,w0,w4,w1],[w145,w85,w0,w4,w1],[w145,w2,w22,w0,w4],[w34,w42,w85,w0,w1],[w62,w42,w100,w0,w1],[0x2020000020200000,w2,w22,w0,w4],[w42,w100,w22,w0,w4],[w42,w100,w0,w7,w1],[w42,w85,w32,w0,w1],[w42,w85,w22,w0,w4],[w100,w137,w3,w0,w1],[w92,w12,w0,w4,w1],[w2,w3,0xf0a00000f0a00000,w0,w4],[w138,w92,w0,w4,w1],[w62,w2,w3,w0,w196],[w145,w104,w2,w0,w1],[w145,w2,w0,w30,w1],[w42,w104,w2,w0,w1],[w42,w293,w0,w4,w1],[w42,w137,w0,w4,w1],[w42,w2,w0,w294,w4],[w42,w2,w0,w295,w4],[w42,w2,w0,w4,w296],[w42,w2,w0,w30,w1],[w237,w297,w2,w0,w4],[w237,w2,w192,w0,w4],[w19,w181,w2,w4,w1],[w19,w104,w2,w0,w1],[w19,w2,w0,w4,w196],[w19,w2,w0,w30,w1],[w298,w2,w22,w0,w4],[w136,w92,w0,w4,w1],[w181,w2,w3,w22,w4],[w104,w2,w3,w22,w0],[w92,w2,w22,w0,w4],[w92,w0,w4,w33,w1],[w85,w180,w0,w4,w1],[w85,w238,w0,w4,w1],[w2,w292,w3,w0,w1],[w2,w3,0xf0aaf0aaf0aaf0aa,w0,w1],[w2,w3,w22,w0,w30],[w2,w180,w22,w0,w4],[w2,w238,w22,w0,w4],[w2,w299,w22,w0,w4],[0x2220222022202220,w137,w0,w4,w1],[w19,0x5510551055105510,w0,w4,w1],[w19,w239,w2,w0,w4],[w19,0xaa20aa20aa20aa20,w0,w4,w1],[w19,w2,w0,w4,w291],[w104,w2,0xdfccdfccdfccdfcc,w0,w1],[0x5f00ff005f00ff00,w2,w3,w22,w0],[0x7530753075307530,w2,w0,w4,w1],[w239,w92,w2,w0,w4],[w239,w2,w0,w4],[0x8a888a888a888a88,w2,w0,w4,w1],[0x8a8aaaaa8a8aaaaa,w2,w22,w0,w4],[w2,w3,w22,w0,0xffa0ff00ffa0ff00],[w2,w274,w0,w4,w1],[w2,0xd0d00000d0d00000,w22,w0,w4],[w2,0xdcdcccccdcdccccc,w22,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsV : Zp true Zak 4 ZgO := Zf (nl := 6) (nx := ZsT) (Zb ZdV 23 [0xb3b90f3b2bac2b5b,0x2b9b5b43b9b21f44,0xbc4fb72f4eb62f]) Zcb ZsS ZsU rfl (by decide +kernel)
def ZsW := Zd ZgO
set_option maxRecDepth 16384 in
lemma ZsX : 60 = ZgO.length := rfl
set_option maxRecDepth 16384 in
def ZgP : List (List Nat) := [[w145,w2,w0,w4,w1],[0xa000a000a000a000,w2,w3,w0,w4,w1],[w138,w42,w2,w0,w4,w1],[w138,w19,w2,w0,w4,w1],[w138,w2,w3,w32,w0,w1],[w138,w2,w3,w22,w0,w4],[w34,w42,w2,w0,w4,w1],[w34,w19,w2,w0,w4,w1],[w34,w85,w2,w3,w0,w1],[w34,w2,w3,w22,w0,w4],[w147,w42,w2,w0,w4,w1],[w62,w42,w2,w0,w4,w1],[w62,w100,w2,w3,w0,w1],[w62,w2,w3,w0,w33,w1],[w42,w100,w0,w4,w1],[w42,w12,w2,w0,w4,w1],[w42,w85,w2,w0,w4,w1],[w42,w85,w0,w4,w1],[w42,w2,w32,w0,w4,w1],[w42,w2,w22,w0,w4],[w42,w2,w0,w4,w7,w1],[w19,w136,w2,w0,w4,w1],[w19,w100,w2,w0,w4,w1],[w19,w12,w2,w0,w4,w1],[w19,w85,w2,w0,w4,w1],[w19,w2,w32,w0,w4,w1],[w19,w2,w22,w0,w4],[w19,w2,w0,w4,w33,w1],[w136,w85,w3,w0,w4,w1],[w136,w2,w3,w22,w0,w4],[w100,w12,w3,w0,w4,w1],[w100,w2,w3,w22,w0,w4],[w100,w2,w3,w0,w7,w1],[w12,w85,w3,w0,w4,w1],[w12,w2,w3,w22,w0,w4],[w85,w2,w3,w32,w0,w1],[w85,w2,w3,w22,w0,w4],[w2,w3,w32,w22,w0,w4],[w2,w3,w22,w0,w4,w33],[w231,w2,w3,w22,w0,w4],[0xfa00fa00fa00fa,w2,w3,w0,w1],[w282,w2,w3,w0,w4,w1],[w145,w12,w2,w0,w4,w1],[w237,w2,w22,w0,w4],[w19,w92,w2,w0,w4,w1],[w19,w2,0xbabababababababa,w0,w4,w1],[w19,w2,w113,w0,w4,w1],[w19,w2,w0,w4,w168,w1],[w255,w2,w0,w4,w1],[w298,w2,w0,w4,w1],[w151,w2,w0,w4,w1],[w297,w2,w3,w22,w0,w4],[w181,w2,w3,w0,w4,w1],[0x5550555055505550,w3,w0,w4,w1],[w104,w12,w2,w3,w0,w1],[w104,w2,w3,w0,w4,w1],[w104,w2,w3,w0,w1],[w92,w2,w0,w4,w1],[0xa0a00000a0a00000,w2,w3,w22,w0,w4],[w12,w2,w3,w0,w30,w1],[0xa0aaa0aaa0aaa0aa,w2,w3,w0,w4,w1],[0xa0f0a0f0a0f0a0f0,w2,w3,w0,w4,w1],[w293,w2,w3,w0,w4,w1],[w137,w2,w3,w0,w4,w1],[w137,w3,w0,w4,w1],[w2,0xaf00af00af00af00,w3,w0,w4,w1],[w2,w3,w192,w22,w0,w4],[w2,w3,w256,w0,w4,w1],[w2,w3,0xf0a0f0a0f0a0f0a0,w0,w4,w1],[w2,w3,w0,w294,w4],[w2,w3,w0,w257,w4,w1],[w2,w3,w0,w295,w4],[w2,w3,w0,w300,w4,w1],[w2,w3,w0,w300,w1],[w2,w3,w0,0xfafa0000fafa0000,w4],[w2,w3,w0,w4,w196],[w2,w3,w0,w4,w296],[w2,w3,w0,w30,w1],[w2,0xcececececececece,w0,w4,w1],[w2,0xcfcccfcccfcccfcc,w0,w4,w1],[w2,w180,w0,w4,w1],[w2,w238,w0,w4,w1],[w2,w299,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsY : Zp true Zak 5 ZgP := Zf (nl := 60) (nx := ZsW) (Zb ZdV 341 [0xb2b3bbc0e3ac36b3,0xb1d1a0fcc0c4bbc5,0x13dbcbc69b2d21f9,0xdca0feb4beb4d731,0x3c0c131f31f12b11,0x616d5d11382f4ceb,0xb5c110c0c117d3b6,0x41ffb445c0e0c6c9,0xd3c13774c6cb0f5b,0xa2b351fadaa79d18,0xed5bdd03bcdbd7ca,0xf000f61f3fd001e4,0xd4c4d0f22b4c0f10,0xfe0f5b43b28c3c2,0x9c40f46c30f05c12,0x17c192f2e00e1ab0,0xf02e571ffb60f50f,0xf6b81f03080f0070,0x61e01e60b1fa1f91,0xf40f22f0ff0f136,0xd70fbb4c1f3e023f,0x60f4b22e00e130fd,0xfcd4b6d4b4bd1f13,0xb663301f20f01f01,0xdad7cf1f6be1f6b6,0xf8fb46bed6b6bccf,0xb314b50f90f12f02,0xc28d22311d84b314,0x1c80f7e08c222f28,0xf3e04da2f0b9c231,0xe17e0113e03db2,0xdc28800f1e20e12e,0xe25d90f3e09d289c,0x232fe0f32f0e2bd0,0x3e0342f1e00ea6b2,0xcb0facac3117d1e1,0xf11f11f31110f66a,0x8d0f8830e111fc0]) Zcb ZsV ZsX rfl (by decide +kernel)
def ZsZ := Zd ZgP
set_option maxRecDepth 16384 in
lemma Zta : 83 = ZgP.length := rfl
set_option maxRecDepth 16384 in
def ZgQ : List (List Nat) := [[w138,w2,w3,w0,w4,w1],[w34,w2,w3,w0,w4,w1],[w147,w2,w3,w0,w4,w1],[w62,w2,w3,w0,w4,w1],[w42,w2,w0,w4,w1],[w19,w2,w0,w4,w1],[w136,w2,w3,w0,w4,w1],[w100,w2,w3,w0,w4,w1],[w12,w2,w3,w0,w4,w1],[w85,w2,w3,w0,w4,w1],[w2,w3,w32,w0,w4,w1],[w2,w3,w22,w0,w4],[w2,w3,w0,w26,w4,w1],[w2,w3,w0,w4,w33,w1],[w2,w3,w0,w4,w7,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztb : Zp true Zak 6 ZgQ := Zf (nl := 83) (nx := ZsZ) (Zb ZdV 442 [0xe2c2f001e27b7b2,0xcb9b221225b20ecb,0x2f1120ecbfb2ebcb,0x4c20e1c0e2db2e2d,0x6c20221c1c3c225c,0xe01eece2f30aa01c,0xc03f002efcf2f220,0x13f117e01008ce,0xe0db0e01e0d23f3,0xc7c0d33f0052f52f,0x2b30e61e024e09cc,0x60f3e7131343f131,0x7dc15b16d50f18c1,0x5e78d77c4c4d1d1e,0xe661f22f3a1f2b3,0xd005d3e981f391f3,0x80f1e99d9bcd70f3,0x53f2e15e9dd003c0,0x1e2c63f221a160e1,0xd2c2c3d1100f02e1,0x160e173f2e12cb,0x140fdc14e81b183f,0xd9c30f889d18821e,0xe12b3c0f1ea008a,0x71f42f293f2c1f3b,0xf100160fa1ebb02f,0xbbedbbbb5da40f20,0x11e1f003b0e7b0e2,0xf6d7b50f7b7b1e1b,0xf7b1b1b122100f20,0xe1b7d5cfd1b1b70,0xbebfd1b0f13b1ddb,0xab0022abab80f2ed,0x8d1e4ab10f02201e,0xdbd00ed51f0041f4,0x2e4d0f2e4adfb2d7,0x10f0a0f0a3f4e5dd,0x11e0110e00e106c0,0x3fb3f4e0b1f1e161,0xe0d3f0e0e0f211c,0x611cd0e10e21e10b,0xe3fcc28b8bd1f1e1,0xbf3f8b0e28b2d011,0x4f004f30f24d22e8,0x1e262200f1f01001,0xe0221e00e20e012f,0xb0e024f1]) Zcb ZsY Zta rfl (by decide +kernel)
def Ztc := Zd ZgQ
set_option maxRecDepth 16384 in
lemma Ztd : 15 = ZgQ.length := rfl
set_option maxRecDepth 16384 in
def ZgR : List (List Nat) := [[w2,w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zte : Zp true Zak 7 ZgR := Zf (nl := 15) (nx := Ztc) (Zb ZdV 25 [0x6c4c5b9c5c6eb1e6,0x8c7e5fb6e53c2bcc,0x5e0b7c0b9b3bdc]) Zcb Ztb Ztd rfl (by decide +kernel)
def ZzF := Zd ZgR
set_option maxRecDepth 16384 in
lemma ZzG : 1 = ZgR.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyt : ZP true ZaI Zak 8 := Zs Zbb Zte (by decide +kernel)

def Zbl : Nat := 9849522676848167088
def Zcv : List Nat := [0,1,2,3]
def ZpQ : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
lemma ZdW : Zu Zbl Zcv ZpQ = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Ztf : Zc true Zcv Zbl (43690,3,[1,2,3],false) := Zi (w := 1) ZdW ZaR Zbh (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztg : Zc true Zcv Zbl (61680,3,[3,1,0],true) := Zi (w := 4) ZdW Zaq Zav (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZkM : List ZD := [(43690,3,[1,2,3],false),(61680,3,[3,1,0],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoP : ∀ p ∈ ZkM, Zc true Zcv Zbl p := by
  intro p hp
  simp only [ZkM, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact Ztf
  · exact Ztg
set_option maxRecDepth 16384 in
def Zyu : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
set_option maxRecDepth 16384 in
def Ziw : ZJ := (Zyu.map (ZM true ZkM),[],[[]],[4,5,7,11,15],[0,1,2,3,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwP : ZG true Zcv Zbl Ziw := ZA (Zt ZoP (by decide +kernel)) (by decide +kernel)
def ZwQ : List Nat := [16,32,128,2048,32768]
def ZwR : List Nat := [1,2,4,8,64,256,512,1024,4096,8192,16384]
def Zth := Zd Ziw.cuts
def Zti := Zd (Ziw.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjT : ZH true Zcv Zbl ZpQ Ziw 2 2 2047 5 11 2048 17600780175361 36028797018963967 ZwQ ZwR Zth Zti := Zv ZdW ZwP (by decide +kernel)
set_option maxRecDepth 16384 in
def ZpR : List (List Nat) := [[3,0,1,2]]
set_option maxRecDepth 16384 in
def ZgS : List (List Nat) := [[w34,w2,w3,w4],[w14,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztj : Zp true Zbl 3 ZgS := Zf (nl := 0) (nx := []) (Zb ZpR 0 []) ZjT (Zr true Zbl 2) rfl rfl (by decide +kernel)
def Ztk := Zd ZgS
set_option maxRecDepth 16384 in
lemma Ztl : 2 = ZgS.length := rfl
set_option maxRecDepth 16384 in
def ZgT : List (List Nat) := [[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztm : Zp true Zbl 4 ZgT := Zf (nl := 2) (nx := Ztk) (Zb ZpR 4 [12816]) ZjT Ztj Ztl rfl (by decide +kernel)
def ZzH := Zd ZgT
set_option maxRecDepth 16384 in
lemma ZzI : 1 = ZgT.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyv : ZP true Zcv Zbl 5 := Zs ZdW Ztm (by decide +kernel)

def Zao : Nat := 9849578202185382704
def ZaO : List Nat := [0,1,2,3,4]
def ZpS : List (Nat × Nat × Nat) := [(0,10,11),(1,4,6),(2,0,4),(3,0,8),(4,7,23)]
set_option maxHeartbeats 0 in
lemma Zbm : Zu Zao ZaO ZpS = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Ztn : Zc true ZaO Zao (4042322160,6,[3,4,1,0],true) := Zi (w := 4) Zbm ZdU ZpO (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zto : Zc true ZaO Zao (2863311530,6,[1,2,3,4],false) := Zi (w := 1) Zbm Zgc Zoe (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztp : Zc true ZaO Zao (1431655765,4,[2,3,4,1],false) := Zi (w := 0) Zbm Zip ZpI (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztq : Zc true ZaO Zao (4294901760,5,[0,1,2,3],false) := Zi (w := 16) Zbm ZdW Zyv (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztr : Zc true ZaO Zao (286331153,3,[2,3,4],false) := Zi (w := 0) Zbm Zaq Zav (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zts : Zc true ZaO Zao (65535,4,[3,0,2,1],false) := Zi (w := 0) Zbm ZdP Zky (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztt : Zc true ZaO Zao (251662080,3,[4,1,0],true) := Zi (w := 8) Zbm Zaq Zav (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZkN : List ZD := [(4042322160,6,[3,4,1,0],true),(2863311530,6,[1,2,3,4],false),(1431655765,4,[2,3,4,1],false),(4294901760,5,[0,1,2,3],false),(286331153,3,[2,3,4],false),(65535,4,[3,0,2,1],false),(251662080,3,[4,1,0],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoQ : ∀ p ∈ ZkN, Zc true ZaO Zao p := by
  intro p hp
  simp only [ZkN, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Ztn
  · exact Zto
  · exact Ztp
  · exact Ztq
  · exact Ztr
  · exact Zts
  · exact Ztt
set_option maxRecDepth 16384 in
def Zyw : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,2,3)]),(0,[]),(1,[]),(2,[]),(3,[(0,0,1)]),(4,[]),(1,[(3,0,2)]),(1,[(1,0,2)]),(1,[(1,0,3)]),(1,[(2,1,2)]),(0,[(0,0,2)]),(3,[]),(5,[]),(0,[(0,0,2),(2,1,4)]),(6,[]),(0,[(2,0,2)]),(3,[(2,2,3)]),(1,[(1,0,2),(0,3,4)]),(0,[(2,0,2),(2,3,4)]),(1,[(3,0,2),(2,1,4)]),(0,[(0,1,2),(2,0,4)]),(0,[(0,1,2)]),(0,[(2,1,2),(2,3,4)]),(1,[(3,0,3)]),(0,[(2,1,2)]),(0,[(2,0,1)]),(1,[(0,2,3)]),(1,[(0,2,3),(2,1,4)]),(0,[(0,0,1)]),(1,[(3,2,3),(1,0,4)]),(1,[(3,2,3)])]
set_option maxRecDepth 16384 in
def Zix : ZJ := (Zyw.map (ZM true ZkN),[],[[]],[4,5,8,9,11,12,13,15,20,21,23,27,31],[0,1,2,3,6,7,10,14,16,17,18,19,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwS : ZG true ZaO Zao Zix := ZA (Zt ZoQ (by decide +kernel)) (by decide +kernel)
def ZwT : List Nat := [16,32,256,512,2048,4096,8192,32768,1048576,2097152,8388608,134217728,2147483648]
def ZwU : List Nat := [1,2,4,8,64,128,1024,16384,65536,131072,262144,524288,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def Ztu := Zd Zix.cuts
def Ztv := Zd (Zix.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zdb : ZH true ZaO Zao ZpS Zix 31 31 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) ZwT ZwU Ztu Ztv := Zv Zbm ZwS (by decide +kernel)
set_option maxRecDepth 16384 in
def Ziy : List (List Nat) := [[14,5,0,9,2,12,1,11,4,7,6,16,23,24,26,28],[15,10,33,32,34,31,36,38,35,37,39,30,40,21,41,17],[3,18,19,42,43,25,8,27,20,13,22,29,44,59,47,55],[48,57,54,58,53,51,52,46,50,49,61,45,56,60]]
set_option maxRecDepth 16384 in
def ZgU : List (List Nat) := [[w34,w142,w2,w3,w4],[w34,w130,w3,w4,w1],[w34,w174,w3,w4,w1],[w34,w2,w195,w3,w1],[w131,w14,w3,w4,w1],[w14,w197,w3,w4,w1],[w14,w3,w0,w4,w236],[w14,w0,w4,w172,w1],[w174,w197,w3,w4,w1],[w34,w289,w2,w3,w4],[w34,0x88a888a888a888a8,w3,w4,w1],[0x80f080f080f080f0,w14,w3,w4,w1],[w14,w3,w0,w4,0xff880000ff880000]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztw : Zp true Zao 4 ZgU := Zf (nl := 0) (nx := []) (Zb Ziy 0 []) Zdb (Zr true Zao 3) rfl rfl (by decide +kernel)
def Ztx := Zd ZgU
set_option maxRecDepth 16384 in
lemma Zty : 13 = ZgU.length := rfl
set_option maxRecDepth 16384 in
def ZgV : List (List Nat) := [[w34,w66,w2,w3,w4,w1],[w34,w87,w2,w3,w4,w1],[w34,w14,w3,w4,w1],[w34,w2,w21,w3,w4,w1],[w34,w2,w56,w3,w4,w1],[w34,w2,w3,w44,w4,w1],[w46,w14,w3,w0,w4,w1],[w66,w14,w3,w0,w4,w1],[w87,w14,w3,w0,w4,w1],[w14,w3,w0,w44,w4,w1],[w14,w3,w0,w4,w99,w1],[w34,w2,w114,w3,w4,w1],[w34,w2,w3,0xccfcccfcccfcccfc,w4,w1],[w34,w2,w3,w4,w154,w1],[w131,w2,w3,w4,w1],[w110,w2,w3,w4,w1],[w66,w174,w3,w0,w4,w1],[w66,w2,w197,w3,w4,w1],[w156,w2,w3,w0,w4,w1],[w142,w2,w3,w0,w4],[0x7700770077007700,w14,w3,w0,w4,w1],[0x7777000077770000,w14,w3,w0,w4,w1],[w14,w3,w0,w4,0xff88ff88ff88ff88,w1],[w130,w3,w0,w4,w1],[w174,w3,w0,w4,w1],[w193,w3,w0,w4,w1],[w2,w197,w3,w4,w1],[w2,w195,w3,w0,w4,w1],[w2,w3,0xccffccccccffcccc,w0,w4,w1],[w2,w3,w0,w4,w236],[w2,w3,w0,w4,w172,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztz : Zp true Zao 5 ZgV := Zf (nl := 13) (nx := Ztx) (Zb Ziy 85 [0xb33229b08b37b36b,0x1cbbcbb29acab0b5,0x2233c1c0b8ebadb2,0xb7cfb6c91166ccdb,0xc8c2abec11dc066f,0x117b6c118bfc4489,0x10d9b100e67cbb00,0x4c4c1cb004ceb3]) Zdb Ztw Zty rfl (by decide +kernel)
def ZtA := Zd ZgV
set_option maxRecDepth 16384 in
lemma ZtB : 31 = ZgV.length := rfl
set_option maxRecDepth 16384 in
def ZgW : List (List Nat) := [[w24,w2,w3,w0,w4,w1],[w34,w2,w3,w4,w1],[w46,w2,w3,w0,w4,w1],[w66,w2,w3,w0,w4,w1],[w87,w2,w3,w0,w4,w1],[w14,w3,w0,w4,w1],[w2,w21,w3,w0,w4,w1],[w2,w56,w3,w0,w4,w1],[w2,w3,w0,w44,w4,w1],[w2,w3,w0,w4,w99,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtC : Zp true Zao 6 ZgW := Zf (nl := 31) (nx := ZtA) (Zb Ziy 228 [0x30e02e15883e04e1,0xb0b00e28c09c01e,0xdbab009b9e37b31d,0xe0c00b0bbb8b0b0b,0x570ceb54e0102d11,0xb0e04d13d2ea52e0,0xcb5885116d05d1e5,0xe1bab5b0101000ea,0x8d0051e2b887d152,0x8b2b77550e1bfb11,0x9d5c1e20e4572b2b,0x3c11e2bd885cad5c,0x2e27b1e2fb881cb1,0xd6b10e27e1eb881c,0x6b6bdd510e711a1c,0x10e2c6e19b6b1001,0x75db2c10e755ed00,0xe4b7551fd14e3b1c,0x8800bb4b4b00f52,0xe910f01e93c0e50e,0x70020f57e0a0e012,7]) Zdb Ztz ZtB rfl (by decide +kernel)
def ZtD := Zd ZgW
set_option maxRecDepth 16384 in
lemma ZtE : 10 = ZgW.length := rfl
set_option maxRecDepth 16384 in
def ZgX : List (List Nat) := [[w2,w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtF : Zp true Zao 7 ZgX := Zf (nl := 10) (nx := ZtD) (Zb Ziy 23 [0xbab1ceb1e6de4bb4,0xb2e68b1e6db77cb9,505727]) Zdb ZtC ZtE rfl (by decide +kernel)
def ZzJ := Zd ZgX
set_option maxRecDepth 16384 in
lemma ZzK : 1 = ZgX.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyx : ZP true ZaO Zao 8 := Zs Zbm ZtF (by decide +kernel)

def ZbV : Nat := 767875453316237992
def Zdc : List Nat := [0,1,2,3]
def ZpT : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
lemma Ziz : Zu ZbV Zdc ZpT = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZtG : Zc true Zdc ZbV (13107,4,[0,2,3],false) := Zi (w := 0) Ziz Zcp Zik (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZkO : List ZD := [(13107,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoR : ∀ p ∈ ZkO, Zc true Zdc ZbV p := by
  intro p hp
  simp only [ZkO, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZtG
set_option maxRecDepth 16384 in
def Zyy : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiA : ZJ := (Zyy.map (ZM true ZkO),[],[[]],[3,5,7,9,11],[0,1,2,4,6,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwV : ZG true Zdc ZbV ZiA := ZA (Zt ZoR (by decide +kernel)) (by decide +kernel)
def ZwW : List Nat := [8,32,128,512,2048]
def ZwX : List Nat := [1,2,4,16,64,256,1024,4096,8192,16384,32768]
def ZtH := Zd ZiA.cuts
def ZtI := Zd (ZiA.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtJ : ZH true Zdc ZbV ZpT ZiA 1 1 2047 5 11 2048 17600780175361 36028797018963967 ZwW ZwX ZtH ZtI := Zv Ziz ZwV (by decide +kernel)
set_option maxRecDepth 16384 in
def Zyz : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgY : List (List Nat) := [[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtK : Zp true ZbV 4 ZgY := Zf (nl := 0) (nx := []) (Zb Zyz 2 [2016]) ZtJ (Zr true ZbV 3) rfl rfl (by decide +kernel)
def ZzL := Zd ZgY
set_option maxRecDepth 16384 in
lemma ZzM : 1 = ZgY.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyA : ZP true Zdc ZbV 5 := Zs Ziz ZtK (by decide +kernel)

def ZbW : Nat := 38486961430248368
def Zdd : List Nat := [0,1,2,3,4]
def ZpU : List (Nat × Nat × Nat) := [(0,6,7),(1,4,6),(2,0,4),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
lemma ZiB : Zu ZbW Zdd ZpU = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZtL : Zc true Zdd ZbW (252645135,6,[0,1,3,4],false) := Zi (w := 0) ZiB ZcZ ZpL (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZkP : List ZD := [(252645135,6,[0,1,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoS : ∀ p ∈ ZkP, Zc true Zdd ZbW p := by
  intro p hp
  simp only [ZkP, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZtL
set_option maxRecDepth 16384 in
def ZyB : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiC : ZJ := (ZyB.map (ZM true ZkP),[],[[]],[4,5,7,8,9,11,12,13,15,19,23],[0,1,2,3,6,10,14,16,17,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwY : ZG true Zdd ZbW ZiC := ZA (Zt ZoS (by decide +kernel)) (by decide +kernel)
def ZwZ : List Nat := [16,32,128,256,512,2048,4096,8192,32768,524288,8388608]
def Zxa : List Nat := [1,2,4,8,64,1024,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def ZtM := Zd ZiC.cuts
def ZtN := Zd (ZiC.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtO : ZH true Zdd ZbW ZpU ZiC 1 1 2097151 11 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,1073742336]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) ZwZ Zxa ZtM ZtN := Zv ZiB ZwY (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyC : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgZ : List (List Nat) := [[w2,w3,w0,w4,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtP : Zp true ZbW 6 ZgZ := Zf (nl := 0) (nx := []) (Zb ZyC 2 [118752]) ZtO (Zr true ZbW 5) rfl rfl (by decide +kernel)
def ZzN := Zd ZgZ
set_option maxRecDepth 16384 in
lemma ZzO : 1 = ZgZ.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyD : ZP true Zdd ZbW 7 := Zs ZiB ZtP (by decide +kernel)

def Zcw : Nat := 10014469530089851642
def ZdX : List Nat := [0,1,2,3]
def ZpV : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
lemma ZkQ : Zu Zcw ZdX ZpV = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZpW : List ZD := []
lemma ZoT : ∀ p ∈ ZpW, Zc true ZdX Zcw p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZyE : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZiD : ZJ := (ZyE.map (ZM true ZpW),[],[[]],[1,3,4,5,6,7,9,11,15],[0,2,8,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxb : ZG true ZdX Zcw ZiD := ZA (Zt ZoT (by decide +kernel)) (by decide +kernel)
def Zxc : List Nat := [2,8,16,32,64,128,512,2048,32768]
def Zxd : List Nat := [1,4,256,1024,4096,8192,16384]
def ZtQ := Zd ZiD.cuts
def ZtR := Zd (ZiD.kws.map Zx)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtS : ZH true ZdX Zcw ZpV ZiD 0 0 127 9 7 128 72624976668147841 9223372036854775807 Zxc Zxd ZtQ ZtR := Zv ZkQ Zxb (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyF : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zha : List (List Nat) := [[w2,w3,w0,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtT : Zp true Zcw 3 Zha := Zf (nl := 0) (nx := []) (Zb ZyF 0 []) ZtS (Zr true Zcw 2) rfl rfl (by decide +kernel)
def ZzP := Zd Zha
set_option maxRecDepth 16384 in
lemma ZzQ : 1 = Zha.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyG : ZP true ZdX Zcw 4 := Zs ZkQ ZtT (by decide +kernel)

def Zh : Nat := 16493347523594611951
set_option maxHeartbeats 0 in
lemma ZtU : Zh < 2 ^ 64 := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZtV : ZaZ Zh stop_T = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZtW : Zc true stop_R stop_T (6148914691236517205,6,[2,5,3,4,1],false) := Zi (w := 0) stop_B ZcU ZxY (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtX : Zc true stop_R stop_T (71777214294589695,9,[5,1,0,4,2],false) := Zi (w := 0) stop_B Zaf Zyp (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtY : Zc true stop_R stop_T (18374966859414961920,8,[2,4,1,0,5],true) := Zi (w := 8) stop_B Zbb Zyt (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtZ : Zc true stop_R stop_T (281470681808895,8,[5,1,3,2,0],false) := Zi (w := 0) stop_B Zbm Zyx (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zua : Zc true stop_R stop_T (13107,3,[3,2,0],false) := Zi (w := 0) stop_B Zaq Zav (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zub : Zc true stop_R stop_T (18374686483949813760,4,[2,1,0,5],true) := Zi (w := 24) stop_B ZdS ZkE (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zuc : Zc true stop_R stop_T (18446744069414584320,9,[3,0,1,2,4],false) := Zi (w := 32) stop_B Zae Zpr (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zud : Zc true stop_R stop_T (9838263505978427528,5,[5,3,2,4],false) := Zi (w := 3) stop_B Ziz ZyA (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zue : Zc true stop_R stop_T (67555025218437360,4,[4,0,1,5],true) := Zi (w := 4) stop_B ZcY ZkG (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zuf : Zc true stop_R stop_T (17294086455919964160,4,[4,0,1,5],true) := Zi (w := 12) stop_B ZcY ZkG (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZoU : Zc true stop_R stop_T (9838263503687778304,4,[3,2,4],false) := Zi (w := 35) stop_B ZdL Zpp (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZoV : Zc true stop_R stop_T (12297829382473034410,7,[5,1,3,4,2],false) := Zi (w := 1) stop_B ZiB ZyD (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZoW : Zc true stop_R stop_T (14757395255531667456,5,[0,3,2,4],false) := Zi (w := 34) stop_B Zjv ZvM (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZoX : Zc true stop_R stop_T (93823560602965,4,[2,5,3,1],false) := Zi (w := 0) stop_B ZdP Zky (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZoY : Zc true stop_R stop_T (1030792151280,3,[0,1,5],true) := Zi (w := 4) stop_B Zaq Zav (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZoZ : Zc true stop_R stop_T (67555025202708480,3,[4,0,1],true) := Zi (w := 36) stop_B ZaR Zbh (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zpa : Zc true stop_R stop_T (281470681743360,6,[1,3,2,0],false) := Zi (w := 32) stop_B Zgc Zoe (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zpb : Zc true stop_R stop_T (14699973484109365248,3,[0,2,4],false) := Zi (w := 42) stop_B Zaq Zav (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zpc : Zc true stop_R stop_T (12249977906276641280,4,[2,4,1,5],true) := Zi (w := 9) stop_B ZkQ ZyG (by decide +kernel)
set_option maxRecDepth 16384 in
def ZkR : List ZD := [(6148914691236517205,6,[2,5,3,4,1],false),(71777214294589695,9,[5,1,0,4,2],false),(18374966859414961920,8,[2,4,1,0,5],true),(281470681808895,8,[5,1,3,2,0],false),(13107,3,[3,2,0],false),(18374686483949813760,4,[2,1,0,5],true),(18446744069414584320,9,[3,0,1,2,4],false),(9838263505978427528,5,[5,3,2,4],false),(67555025218437360,4,[4,0,1,5],true),(17294086455919964160,4,[4,0,1,5],true),(9838263503687778304,4,[3,2,4],false),(12297829382473034410,7,[5,1,3,4,2],false),(14757395255531667456,5,[0,3,2,4],false),(93823560602965,4,[2,5,3,1],false),(1030792151280,3,[0,1,5],true),(67555025202708480,3,[4,0,1],true),(281470681743360,6,[1,3,2,0],false),(14699973484109365248,3,[0,2,4],false),(12249977906276641280,4,[2,4,1,5],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zpd : ∀ p ∈ ZkR, Zc true stop_R stop_T p := by
  intro p hp
  simp only [ZkR, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ZtW
  · exact ZtX
  · exact ZtY
  · exact ZtZ
  · exact Zua
  · exact Zub
  · exact Zuc
  · exact Zud
  · exact Zue
  · exact Zuf
  · exact ZoU
  · exact ZoV
  · exact ZoW
  · exact ZoX
  · exact ZoY
  · exact ZoZ
  · exact Zpa
  · exact Zpb
  · exact Zpc
set_option maxRecDepth 16384 in
def ZyH : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[(0,1,2),(0,4,5)]),(2,[]),(3,[(0,1,3),(0,4,5)]),(4,[]),(5,[]),(6,[]),(7,[]),(1,[(0,0,1),(0,1,2),(0,4,6)]),(2,[(0,2,4)]),(3,[(1,2,3)]),(6,[(1,0,3),(0,1,2),(0,3,6)]),(2,[(0,0,2),(0,3,5)]),(8,[]),(6,[(0,1,3),(0,1,2),(1,3,6)]),(0,[(0,0,1)]),(9,[]),(10,[]),(6,[(1,2,3),(0,1,5)]),(7,[(1,1,2)]),(6,[(1,0,3),(1,2,3),(0,1,6)]),(3,[(1,2,3),(0,1,4),(1,3,6)]),(6,[(1,0,3),(0,1,2),(1,3,6)]),(10,[(1,0,1)]),(3,[(0,1,4),(1,3,5)]),(7,[(1,1,3)]),(6,[(1,0,4),(1,2,3),(0,1,6)]),(1,[(0,0,1),(0,1,2),(1,3,6)]),(3,[(0,1,4)]),(6,[(0,1,2)]),(11,[]),(1,[(0,1,2),(1,1,2),(0,4,6)]),(2,[(0,2,3),(1,2,3),(0,0,6)]),(1,[(0,1,2),(1,1,2)]),(2,[(1,2,3),(0,2,3)]),(2,[(0,2,3),(0,0,3)]),(1,[(0,1,2),(0,2,4)]),(3,[(0,1,4),(0,3,4)]),(0,[(0,1,4)]),(0,[(1,0,2)]),(6,[(0,1,2),(0,1,3),(1,0,3)]),(0,[(1,0,3)]),(6,[(0,1,2),(0,1,3)]),(0,[(1,2,3)]),(2,[(0,2,3)]),(3,[(0,0,1)]),(1,[(0,1,2),(0,0,1)]),(2,[(0,2,3),(0,2,4)]),(3,[(0,0,1),(1,2,3)]),(6,[(0,1,2),(1,0,3)]),(11,[(1,2,4)]),(3,[(0,1,4),(1,2,3)]),(6,[(0,1,2),(1,3,4)]),(11,[(1,3,4)]),(6,[(0,1,2),(1,0,4)]),(11,[(1,2,3)]),(6,[(1,1,2)]),(2,[(1,2,3)]),(3,[(1,1,4)]),(2,[(1,2,3),(0,0,5)]),(1,[(0,1,4)]),(1,[(0,1,4),(1,1,2),(0,0,6)]),(2,[(1,2,3),(0,4,5)]),(1,[(0,0,1),(1,1,2),(0,4,6)]),(2,[(0,2,4),(1,2,3),(0,0,6)]),(1,[(0,0,1),(1,1,2)]),(2,[(1,2,3),(0,2,4)]),(3,[(0,0,1),(1,1,4)]),(12,[(1,1,3)]),(6,[(1,1,2),(0,3,5)]),(3,[(1,1,4),(0,3,5)]),(6,[(1,1,2),(0,3,5),(1,0,6)]),(3,[(1,1,4),(0,3,5),(1,2,6)]),(6,[(1,0,3),(1,1,2),(0,3,6)]),(3,[(1,2,3),(1,1,4),(0,3,6)]),(2,[(3,1,2),(1,2,3),(0,0,6)]),(6,[(1,3,4),(1,1,2),(0,3,6)]),(6,[(1,0,4),(1,1,2),(0,3,6)]),(3,[(3,1,3),(0,4,5)]),(3,[(1,1,4),(0,0,5)]),(3,[(1,2,3),(1,1,4),(0,0,6)]),(2,[(3,1,2),(1,2,3),(0,4,6)]),(6,[(1,1,2),(1,0,3)]),(3,[(1,1,4),(1,2,3)]),(3,[(3,1,4),(1,2,3)]),(2,[(1,2,3),(3,1,2)]),(6,[(1,1,2),(1,3,4)]),(6,[(1,1,2),(1,3,4),(0,5,6)]),(3,[(3,1,4)]),(6,[(1,1,2),(1,0,4)]),(1,[(0,2,4),(1,1,5)]),(2,[(0,0,3),(1,2,5)]),(2,[(0,2,4),(0,0,3),(1,2,6)]),(3,[(0,0,1),(0,3,4),(1,2,6)]),(2,[(0,0,3),(1,2,5),(0,4,6)]),(13,[]),(1,[(0,0,1),(1,0,1),(0,2,4),(1,1,7)]),(3,[(0,0,1),(0,3,4),(1,1,6)]),(1,[(0,2,4),(1,1,5),(0,0,6)]),(3,[(0,3,4),(1,1,5)]),(1,[(0,2,4)]),(6,[(0,0,1),(0,1,3),(1,0,6)]),(6,[(1,1,3),(0,1,3),(1,0,6)]),(6,[(1,0,3),(0,1,3),(0,2,3)]),(2,[(0,0,3)]),(6,[(0,1,3),(1,0,5)]),(6,[(1,0,3),(0,1,3)]),(2,[(0,0,3),(0,2,4)]),(6,[(1,0,3),(0,1,3),(1,3,4)]),(6,[(1,3,4),(1,0,5),(0,1,3)]),(6,[(0,0,1),(0,1,3),(1,4,6)]),(6,[(1,3,4),(0,1,3)]),(1,[(0,0,1),(0,2,4),(1,3,6)]),(3,[(0,3,4)]),(6,[(0,1,3),(1,4,5)]),(3,[(0,0,1),(0,3,4)]),(6,[(0,2,4),(0,1,3),(1,4,6)]),(2,[(0,2,4),(3,1,5)]),(2,[(0,2,4),(3,1,2)]),(3,[(1,2,3),(0,3,4)]),(6,[(1,0,3),(0,1,3),(1,4,6)]),(6,[(0,1,3)]),(3,[(0,3,4),(1,3,4)]),(3,[(0,3,4),(1,3,4),(1,2,3)]),(6,[(0,1,3),(1,1,3),(1,0,3)]),(3,[(0,3,4),(1,2,3),(1,3,4),(0,0,7)]),(6,[(0,1,3),(1,1,3)]),(3,[(0,3,4),(1,3,4),(0,0,6)]),(6,[(1,1,3),(0,1,3),(1,0,4)]),(2,[(0,0,2)]),(2,[(0,0,2),(1,3,5)]),(6,[(0,1,3),(0,2,3)]),(2,[(0,0,2),(0,2,4)]),(1,[(0,2,4),(0,1,4)]),(2,[(0,0,3),(0,0,2)]),(2,[(0,0,3),(1,0,1)]),(2,[(1,0,2)]),(3,[(1,1,3)]),(2,[(1,0,2),(0,4,5)]),(1,[(1,1,3)]),(2,[(1,1,2)]),(2,[(1,1,2),(0,0,5)]),(1,[(0,0,1),(0,0,3),(1,5,6)]),(2,[(1,1,2),(0,4,5)]),(2,[(0,2,4),(0,0,5)]),(2,[(0,2,4),(1,0,1)]),(6,[(0,2,4),(0,1,3),(1,0,4)]),(2,[(0,2,4),(3,0,5)]),(6,[(0,2,4),(0,1,3)]),(2,[(0,2,4),(3,0,2)]),(2,[(1,0,1)]),(2,[(1,0,1),(0,2,5)]),(1,[(0,2,4),(1,3,4)]),(11,[(1,2,3),(1,4,5)]),(6,[(0,1,3),(1,0,4)]),(3,[(0,3,4),(2,1,4),(2,2,6)]),(3,[(0,3,4),(2,1,4)]),(2,[(3,0,2)]),(2,[(3,1,2)]),(2,[(1,0,3)]),(2,[(1,0,3),(0,4,5)]),(1,[(0,0,1),(1,2,4),(0,5,6)]),(2,[(1,0,3),(0,2,4),(0,5,6)]),(1,[(0,0,1),(1,2,4),(0,1,6)]),(1,[(1,2,4),(0,1,5)]),(2,[(1,0,3),(0,2,5)]),(3,[(1,3,4)]),(1,[(0,0,1),(1,2,4)]),(2,[(0,2,4),(1,0,3)]),(3,[(0,0,1),(1,3,4)]),(10,[(1,0,2)]),(3,[(1,3,4),(1,2,3)]),(6,[(1,1,3),(1,0,3)]),(3,[(1,2,3),(1,3,4),(0,0,6)]),(6,[(1,1,3),(1,3,4),(0,1,6)]),(6,[(1,1,3),(1,3,4)]),(3,[(1,3,4),(0,0,5)]),(6,[(1,1,3)]),(1,[(0,0,1),(1,2,4),(0,0,6)]),(6,[(1,1,3),(1,0,4)]),(3,[]),(1,[(1,2,3)]),(2,[(1,1,3)]),(2,[(1,1,3),(0,0,5)]),(3,[(0,1,3)]),(1,[(0,0,1),(1,2,3),(0,1,6)]),(1,[(1,2,3),(0,1,5)]),(2,[(1,1,3),(0,2,5)]),(1,[(0,0,1),(1,2,3)]),(2,[(1,1,3),(0,2,4)]),(6,[(1,0,3),(1,1,4),(0,3,6)]),(6,[(1,0,3),(1,1,4)]),(1,[(0,0,1),(1,2,3),(0,4,6)]),(6,[(1,1,4),(0,3,5)]),(6,[(1,1,4)]),(1,[(0,1,4),(1,2,5)]),(3,[(0,1,3),(1,4,5)]),(1,[(0,1,4),(1,2,5),(0,0,6)]),(6,[(0,2,3),(1,1,5),(1,0,5)]),(6,[(0,2,3),(1,1,5)]),(1,[(0,1,4),(0,0,1),(1,2,5)]),(3,[(1,2,3),(0,1,3),(1,4,6)]),(6,[(0,2,3),(1,1,5),(1,0,3)]),(2,[(0,2,4),(0,0,2),(1,3,6)]),(2,[(0,0,2),(1,3,5),(3,1,2),(2,0,7)]),(2,[(3,1,2),(0,0,2),(1,3,6)]),(6,[(1,3,4),(0,2,3),(1,1,6)]),(6,[(1,0,4),(0,2,3),(1,1,6)]),(6,[(0,2,3)]),(3,[(0,1,3),(1,2,5)]),(6,[(0,2,3),(1,0,5)]),(3,[(1,2,3),(0,1,3)]),(1,[(0,0,1),(0,1,4),(1,3,6)]),(6,[(0,0,1),(0,2,3),(1,4,6)]),(6,[(1,0,3),(0,2,3),(1,4,6)]),(6,[(0,2,3),(1,4,5)]),(2,[(1,0,2),(0,3,5)]),(1,[(0,1,4),(1,1,4),(0,2,6)]),(2,[(0,0,2),(1,0,2),(0,3,6)]),(3,[(0,1,3),(1,1,3)]),(1,[(0,1,4),(1,1,4)]),(2,[(0,0,2),(1,0,2)]),(6,[(0,2,3),(1,2,3)]),(6,[(2,2,3)]),(6,[(0,2,3),(1,0,3)]),(2,[(2,0,2),(0,0,2)]),(2,[(0,0,2),(3,1,2),(2,0,6)]),(2,[(0,0,2),(3,1,2)]),(2,[(1,0,1),(0,3,5)]),(6,[(0,2,3),(1,3,4)]),(6,[(0,2,3),(1,0,4)]),(6,[(0,2,3),(1,0,4),(2,2,4),(2,3,7)]),(3,[(0,0,1),(3,1,3),(1,2,6)]),(1,[(3,1,4),(0,1,4)]),(6,[(0,2,3),(2,2,4),(2,3,6)]),(3,[(1,2,3),(1,1,3),(0,4,6)]),(3,[(1,1,3),(0,4,5)]),(3,[(1,1,3),(0,4,5),(0,0,5)]),(1,[(0,0,1),(1,0,1),(1,1,4),(0,2,7)]),(1,[(0,0,1),(1,1,4),(0,2,6)]),(2,[(0,2,4),(1,0,2),(0,3,6)]),(3,[(0,0,1),(1,1,3),(0,4,6)]),(6,[(1,3,4),(1,2,3),(0,1,6)]),(1,[(0,0,1),(1,1,4)]),(2,[(0,2,4),(1,0,2)]),(3,[(0,0,1),(1,1,3)]),(3,[(1,1,3),(1,2,3)]),(6,[(1,2,3),(1,0,3)]),(3,[(1,2,3),(1,1,3),(0,0,6)]),(2,[(1,0,2),(0,4,5),(3,1,6)]),(14,[]),(6,[(1,2,3),(1,3,4)]),(15,[]),(6,[(1,2,3)]),(3,[(1,1,3),(0,0,5)]),(1,[(0,0,1),(0,0,4),(1,5,6)]),(6,[(0,3,4),(1,2,3),(1,0,4)]),(6,[(0,3,4),(1,2,3)]),(6,[(1,2,3),(1,0,4)]),(1,[(0,0,1),(1,1,3),(0,2,6)]),(1,[(1,1,3),(0,2,5)]),(1,[(0,0,1),(1,1,3)]),(2,[(1,1,2),(0,2,4)]),(6,[(1,0,3),(1,2,4),(0,3,6)]),(6,[(1,0,3),(1,2,4)]),(1,[(0,0,1),(1,1,3),(0,4,6)]),(6,[(1,2,4),(0,3,5)]),(6,[(1,2,4)]),(1,[(1,1,3),(0,0,5)]),(1,[(1,1,3),(2,1,3)]),(1,[(0,0,1),(0,2,5)]),(2,[(0,2,4),(0,3,5)]),(1,[(0,0,1),(1,2,5),(0,4,6)]),(2,[(0,2,4),(1,3,5),(0,0,6)]),(1,[(0,0,1),(1,2,5)]),(2,[(0,2,4),(1,3,5)]),(3,[(0,0,1),(1,4,5)]),(1,[(0,0,1),(0,4,5),(1,2,6)]),(2,[(0,2,4),(0,0,5),(1,3,6)]),(6,[(2,2,3),(1,0,3)]),(1,[(0,0,1),(1,0,1),(1,4,5),(0,2,7)]),(1,[(0,0,1),(1,4,5),(0,2,6)]),(2,[(0,2,4),(1,0,5),(0,3,6)]),(3,[(0,0,1),(1,3,5),(0,4,6)]),(1,[(0,0,1),(1,4,5)]),(2,[(0,2,4),(1,0,5)]),(3,[(0,0,1),(1,3,5)]),(1,[(0,0,1),(1,3,5)]),(2,[(0,2,4),(1,1,5)]),(6,[(0,2,4),(1,0,3),(1,3,4)]),(6,[(1,0,3),(1,3,4),(0,2,6)]),(6,[(0,2,4),(1,0,3)]),(2,[(0,2,4),(2,3,5),(1,1,6)]),(2,[(0,2,4),(2,3,5)]),(2,[(0,2,4),(3,3,5)]),(2,[(0,2,4),(2,0,5),(1,1,6)]),(2,[(0,2,4),(2,0,5)]),(2,[(0,2,4),(3,0,5),(3,1,5)]),(16,[(1,1,2)]),(2,[(0,2,4),(3,1,5),(2,0,6)]),(2,[(0,2,4),(3,2,3),(1,1,6)]),(2,[(3,2,3),(0,2,4)]),(2,[(2,2,3),(0,2,4)]),(2,[(0,2,4),(2,0,2),(1,1,6)]),(2,[(2,0,2),(0,2,4)]),(2,[(0,2,4),(3,1,2),(2,0,6)]),(1,[(0,0,1),(1,3,4)]),(1,[(0,0,1),(1,0,1),(1,3,4),(0,2,7)]),(17,[]),(6,[(1,3,4),(0,2,5),(1,0,5)]),(6,[(0,2,4),(1,3,4)]),(16,[]),(6,[(1,3,4),(0,2,5)]),(3,[(0,0,1),(2,4,5)]),(3,[(0,0,1),(2,3,5)]),(16,[(3,0,3)]),(16,[(3,0,2)]),(3,[(3,1,4),(0,0,1)]),(3,[(3,1,3),(0,0,1)]),(1,[(0,0,1),(2,2,5)]),(1,[(0,0,1),(3,2,5)]),(1,[(0,0,1),(1,0,1),(2,4,5),(1,3,7)]),(1,[(0,0,1),(2,4,5)]),(1,[(0,0,1),(3,4,5)]),(1,[(0,0,1),(1,0,1),(2,0,4),(2,1,7)]),(1,[(0,0,1),(3,3,5)]),(3,[(0,0,1),(2,3,5),(1,2,6)]),(1,[(3,1,2),(0,0,1)]),(1,[(2,1,2),(0,0,1)]),(1,[(0,0,1),(1,0,1),(3,1,4),(1,3,7)]),(1,[(3,1,4),(0,0,1)]),(1,[(0,0,1),(2,1,4)]),(1,[(0,0,1),(2,1,3)]),(6,[(1,0,3)]),(6,[(1,0,3),(1,3,4)]),(2,[(2,2,3)]),(3,[(2,1,4),(1,2,3),(3,5,6)]),(3,[(2,1,4),(1,2,3)]),(3,[(1,2,3),(3,1,3)]),(2,[(3,0,2),(3,1,2)]),(6,[(1,0,3),(2,2,4)]),(2,[(3,1,2),(2,0,5)]),(6,[(1,3,4),(0,1,5)]),(1,[(0,0,1),(1,3,4),(0,2,6)]),(6,[(1,3,4),(0,1,5),(1,0,5)]),(6,[(1,3,4)]),(1,[(0,0,1),(1,3,4),(0,1,6)]),(18,[]),(6,[(1,3,4),(1,0,5)]),(3,[(2,1,4),(2,3,5)]),(3,[(2,1,4)]),(3,[(3,1,3)]),(6,[(2,2,4),(1,3,4)]),(6,[(1,0,4)]),(3,[(2,1,4),(2,2,5)]),(3,[(2,1,3)]),(6,[(2,2,4),(1,0,4)]),(6,[(1,0,4),(2,2,4),(2,3,6)]),(3,[(3,1,3),(1,2,5)]),(1,[(0,0,1),(3,1,4),(1,3,6)]),(6,[(2,2,4)]),(6,[(2,2,4),(2,3,5)])]
set_option maxRecDepth 16384 in
def Zjy : List Zah := ZyH.map (ZM true ZkR)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjE : ∀ x ∈ Zjy, Zch true stop_R stop_T x := Zt Zpd (by decide +kernel)
set_option maxRecDepth 16384 in
def Zxe : List Nat := [8,1787,4079,2731,648,422,1364,16,1881,2283,2734,1233,4,1948,4091,2407,3251,2924,3248,747,4014,1007,4027,2921,11321921,10381600,15956354,13448192,12120576,13580706,15708672,10248450,2368512,2367744,5470626,5267712]
set_option maxRecDepth 16384 in
def Zxf : List Nat := [10369738,13448256,13576582,10377506,12384962,13447680,10255042,15690114,15706818,10254722,3236096,12100096,10002944,3187200,1090048,15706851,5466531,10377825,10377505,10410593,10287810,10115681,10148449,13576906,10244362,13444106,13448261,12374528,12384994,13444098,9660802,1049602,15579874,4477184,5267712,9986826,12982986,13444618,10244608,14903682,10619266,13448192,15577600,10375680,12505600,10255074,5317632,12362240,15690118,10369414,13448258,10377922,10377602,12507842,10252544,10369410,15165826,10447234,15182530,10885506,12382720,12341504,9986304,6666946,5334016,5335426,6574336,10768640,10886338,12122818,10369442,2400768,10248448,10447266,15690146,15706850,6332928,15706819,13855107,13855110,12507745,10287842,10410690,12245601,12374786,10377474,10244352]
set_option maxRecDepth 16384 in
def Zj : List (List Nat) := [[4,7,17,19,5,25,1048705,0,13,9,23,45,10,16,3,1048706],[2,1048707,1048703,68,48,50,6,1048702,1048708,30,8,60,1302,130,1,38],[2437,53,308,2052,55,12,3461,184,37,95,137,113,3076,11,1048709,180],[1048710,145,1048711,151,1048717,858,115,59,46,1507,39,1048700,58,1122,150,1048714],[62,35,1048713,107,1238,1048712,136,57,70,129,26,1048701,34,1819,138,1048699],[196,92,3168,1048704,211,917,144,1494,20,1048715,103,91,1048727,104,1558,94],[1173,52,1048698,41,32,132,195,4664,28,1883,1009,250,252,1109,254,1048721],[131,43,1048716,208,1814,117,1048696,79,139,1314,159,36,1048693,119,1271,216],[112,1048723,220,1243,44,118,465,143,4894,31,66,1048728,1048726,109,1429,236],[306,5320,1048695,78,285,170,1048749,275,277,200,49,5346,1048725,246,271,1048730],[351,160,224,2342,54,166,958,3576,248,244,4885,122,1048718,4093,2173,111],[1526,1659,1048720,228,142,1048697,1048744,47,1048685,61,161,168,176,1048759,140,1822],[5308,90,158,152,4408,729,1788,14,106,1048691,281,239,1130,1048745,73,88],[1048692,33,1048731,108,4371,2144,724,878,780,1048722,1048724,295,290,1048694,929,3196],[1048765,1048763,1048766,1048754,1048750,1048751,345,2238,162,303,1048719,314,1048729,1048732,1048684,1048690],[4279,4892,4886,1276,1048741,1048762,1048742,1048736,217,1048578,165,1048769,341,1048737,4899,853],[1048734,1656,164,282,299,1434,84,85,1048746,1048676,1048686]]
lemma capStep {D D' : List Zk} (hD : Ze Zh D) (hs : List Nat) (h : Zdt Zh Zjy D Zxf Zxe D' hs = true) : Ze Zh D' := Zja ZtU ZtV ZjE hD D' hs h
set_option maxRecDepth 16384 in
def Zg : List (List Nat) := [[w1,w0,w2,w3,w5,w4,w6,w7,w8,w11,w10,w12,w13,w9,w17,w20],[w16,w14,w23,w25,w27,w29,w31,w26,w28,w30,w35,w38,w39,w37,w40,w45],[w43,w47,w49,w50,w53,w58,w59,w57,w60,w55,w61,w65,w64,w63,w67,w69],[w68,w71,w74,w73,w79,w81,w77,w72,w78,w80,w19,w76,w84,w83,w88,w89],[w18,w93,w96,w42,w97,w101,w108,w107,w109,w127,w125,w119,w120,w124,w121,w122],[w126,w123,w135,w132,w134,w133,w128,w146,w164,w160,w162,w159,w161,w163,w158,w177],[w178,w175,w176,w179,w213,w214,w210,w212,w220,w205,w206,w209,w216,w217,w215,w218],[w219,w200,w201,w202,w203,w204,w198,w207,w208,w211,w199,w243,w245,w246,w247,w248],[w251,w252,w253,w249,w250,w240,w241,w242,w244,w316,w317,w318,w319,w321,w306,w308],[w309,w310,w311,w312,w314,w315,w320,w313,w302,w307,w303,w304,w305,w235,w301,0x404040f0000000f],[0xfbfbfbf0fffffff0,0xffffbbb0fffffff0,0x11001f0011001f,0x11111313ffffffff,0xeaeae2e2eaeae2e2,0xeeeee2e2eeeee2e2,0xffb0ffb0fff0fff0,0xbbb0bbb0fff0fff0,0xbbbbb0b0fffff0f0,0xfff0ff30fff0fff0,0xfafaf2f2fafafafa,0xffffa2a2ffffaaaa,0xffffb0b0fffff0f0,0xfffff2f2fffffafa,0x3f0000003f,0x30300000f0f],[0x1111131311111313,0x33333030fffff0f0,0xffaaffa0ffaaffa0,0xfff0ffc0fff0ffc0,0xffff8080ffff8080,0xffffffc0ffffffc0]]
def Zug : List Zk := Zo Zg 256 5 [0x408100c3680]
set_option maxHeartbeats 0 in
lemma ZjU : Ze Zh Zug := capStep (ZdJ Zh) (Zn 362 0 0 (Zb Zj 0 (unW 0 0))) (by decide +kernel)
def Zhm : List Zk := Zo Zg 256 6 [0x40811640c99,0x4207430941d,0x4082594301d,0x420ac2c301d,0x4209c2c301d,0x46808d4301d,0x42008d4301d,0x380408d4301d,0x45c08ac301d,0x41808d4541d,0x500409640c1d,0x380998240c1d,0x62808240c1d,0x22c0408240c1d,0x143884400c1d]
set_option maxHeartbeats 0 in
lemma Znl : Ze Zh Zhm := capStep ZjU (Zn 362 1 0 (Zb Zj 6 (unW 0x15adf7b2df33153df653df 2))) (by decide +kernel)
def Zhn : List Zk := Zo Zg 256 6 [0x3808848c0c1d,0x420ac402c1d,0x45c08ac401d,0x143808843c1d,0x142818843c1d,0x140420843c1d,0x40812303035,0x380a34100c35,0x68408100c35,0x2880408100c35,0x500408100e39,0x46808103129,0x42008103129,0x380408103129,0x41808105529]
set_option maxHeartbeats 0 in
lemma Znm : Ze Zh Zhn := capStep ZjU (Zn 362 1 0 (Zb Zj 11 (unW 0x53381f050ecc0df037b2df 2))) (by decide +kernel)
set_option maxRecDepth 16384 in
def Zuh : List Zk := (Zhm ++ Zhn)
set_option maxRecDepth 16384 in
lemma ZI : Ze Zh Zuh := (Za Znl Znm)
def Zho : List Zk := Zo Zg 256 7 [0x140408100df099,0x14040810544899,0x40810240c5499,0x140408100d0c99,0x140408110c99,0x4081024f40c99,0x40810244c0c99,0x14040811680c99,0xfc040810240c99,0x14280440100c99,0x140408d8100c99,0x2804088c100c99,0x16c0408100c99,0x14c0408100c99,0x142804083c1099]
set_option maxHeartbeats 0 in
lemma Znn : Ze Zh Zho := capStep ZI (Zn 362 30 0 (Zb Zj 39 (unW 0xa8fd6f89d6f2e4da0df881fda0dfa811ef2e4a8fa8f1b92f9811efa8f8811ef81f81f1b9b8811ef9b8811efbe0df87cbe0df2e49811ef916df49811ef8811ef 8))) (by decide +kernel)
def Zhp : List Zk := Zo Zg 256 7 [0x41808100c5581,0x42008100d81,0x500408100d81,0x46808100c30f9,0x42008100c30f9,0x42008102c0cf9,0x420099c100cf9,0x42008b8100cf9,0x4223c08100cf9,0x140408d8100e8d,0x46808100c30a5,0x42008100c30a5,0x380408100c30a5,0x42008106ca5,0x380408106ca5]
set_option maxHeartbeats 0 in
lemma Zno : Ze Zh Zhp := capStep ZI (Zn 362 30 0 (Zb Zj 21 (unW 0x82b58b8816df382bb7adfe24dfc3fdfcfedfc04df0e38b811efd6f1e4 4))) (by decide +kernel)
def Zhq : List Zk := Zo Zg 256 7 [0x41808100c54a5,0x42008102c0ca5,0x70041808100ca5,0x1f4042008100ca5,0x39f408100ca5,0x418081031a1,0x42008100da1,0x380408100da1,0x28041808100e91,0x42008240c30dd,0x380408240c30dd,0x70041808240cdd,0x28041808240cdd,0x46808240cdd,0x42008240cdd]
set_option maxHeartbeats 0 in
lemma Znp : Ze Zh Zhq := capStep ZI (Zn 362 30 0 (Zb Zj 42 (unW 0x61f67fa3a3361f33a30e61f7c8002b0081d2df88332b8f00df18b9f0df001df08b09f0df2bc04df32b 6))) (by decide +kernel)
def Zhr : List Zk := Zo Zg 256 7 [0x380408240cdd,0x42008100c312d,0x380408100c312d,0x70041808100d2d,0x28041808100d2d,0x46808100d2d,0x42008100d2d,0x380408100d2d,0x42008240d701d,0x42008240cb01d,0x140420083cb01d,0x418087430941d,0x420082430941d,0x3804082430941d,0x42008740c941d]
set_option maxHeartbeats 0 in
lemma Znq : Ze Zh Zhr := capStep ZI (Zn 362 30 0 (Zb Zj 32 (unW 0x81fc9f373df3c9ff0f81fc9fd1f6c9f335df1c811ef42f0e042f42f30eb9f0e42f61f160df8b61f58b55 6))) (by decide +kernel)
def Zhs : List Zk := Zo Zg 256 7 [0x1404202c30481d,0x420082430481d,0x3804082430481d,0x14051c0840481d,0x1404200840481d,0x1438040840481d,0x1428041840481d,0x14042040481d,0x14041808d8481d,0x42024740c301d,0x420242c0c301d,0x385808240c301d,0x42080240c301d,0x42008cc0c301d,0x380408cc0c301d]
set_option maxHeartbeats 0 in
lemma Znr : Ze Zh Zhs := capStep ZI (Zn 362 30 0 (Zb Zj 21 (unW 0x42fa4f036373df367f92fa0e392f92f552e350e3 3))) (by decide +kernel)
def Zht : List Zk := Zo Zg 256 7 [0x1404081194301d,0x1404202cb4301d,0x4680824b4301d,0x4200824b4301d,0x38040824b4301d,0x41808ac2c301d,0x1404203c2c301d,0x4189c082c301d,0x140420602c301d,0x41808d4301d,0x14046808e0301d,0x14042008e0301d,0x14380408e0301d,0x468600824301d,0x420600824301d]
set_option maxHeartbeats 0 in
lemma Zns : Ze Zh Zht := capStep ZI (Zn 362 30 0 (Zb Zj 28 (unW 0x6cb6563cb30e62181f36181f341f5db9f181f34bb90df5d811ef 4))) (by decide +kernel)
def Zhu : List Zk := Zo Zg 256 7 [0x3804600824301d,0x4689c0810301d,0x4209c0810301d,0x38049c0810301d,0x14045c083c301d,0x42008240d301d,0x380408240d301d,0x2804180824e41d,0x4200824e41d,0x38040824e41d,0x14045c082c6c1d,0x140420082c6c1d,0x143804082c6c1d,0x142804182c6c1d,0x1404202c6c1d]
set_option maxHeartbeats 0 in
lemma Znt : Ze Zh Zhu := capStep ZI (Zn 362 30 0 (Zb Zj 38 (unW 0x67fad0dfa33ad0dfad0dfec50e38cfb11df8bc811ef8b8cf8cf373dfe811efaa8cfc811efb77dfb4fb4f63f70df654b7b3cb37d 7))) (by decide +kernel)
def Zhv : List Zk := Zo Zg 256 7 [0x140418084c6c1d,0x28041808246c1d,0x42008246c1d,0x380408246c1d,0x42008240d341d,0x385808240d341d,0x42008240c541d,0x500408240c541d,0x4180824b4541d,0x14041808e0541d,0x418600824541d,0x4189c0810541d,0x2804180825a41d,0x140418084d0c1d,0x28041808250c1d]
set_option maxHeartbeats 0 in
lemma Znu : Ze Zh Zhv := capStep ZI (Zn 362 30 0 (Zb Zj 21 (unW 0x7c7cc811ef81f181f70f1331df933edfb4f0f0df1f0df8b50f0df67fa30f0df 4))) (by decide +kernel)
def Zhw : List Zk := Zo Zg 256 7 [0x1405f82d140c1d,0x1404202d140c1d,0x5f80825140c1d,0x4200825140c1d,0x38040825140c1d,0x4680825500c1d,0x4200825500c1d,0x1404082dfc0c1d,0x40825fc0c1d,0x4180826400c1d,0x40825940c1d,0x14042009a80c1d,0x140420402c0c1d,0x42008ac2c0c1d,0x420088c2c0c1d]
set_option maxHeartbeats 0 in
lemma Znv : Ze Zh Zhw := capStep ZI (Zn 362 30 0 (Zb Zj 19 (unW 0x375f331b0e040f14f00d9fd9f099dfb39 3))) (by decide +kernel)
def Zhx : List Zk := Zo Zg 256 7 [0x143808842c0c1d,0x14a018842c0c1d,0x142818842c0c1d,0x140600842c0c1d,0x140420842c0c1d,0x1438842c0c1d,0x140420d02c0c1d,0x4209c082c0c1d,0x42090082c0c1d,0x14a05c082c0c1d,0xbc0420082c0c1d,0x14a020082c0c1d,0x143920082c0c1d,0x1438a0082c0c1d,0x1584a0082c0c1d]
set_option maxHeartbeats 0 in
lemma Znw : Ze Zh Zhx := capStep ZI (Zn 362 30 0 (Zb Zj 36 (unW 0x2e0df8e0df503b53b51e3070001ff337e0df2e0df00e6adf0f6adf02e0df02e0df62e0dfe6adf2e0df62e0df9f2dfe6adf2e0df3be9f3b 7))) (by decide +kernel)
def ZdY : List Zk := Zo Zg 256 7 [0x28041808d40c1d,0x42008d40c1d,0x380408d40c1d,0x14042009ac0c1d,0x4200824f40c1d,0x50040824f40c1d,0x42008244c0c1d,0x500408244c0c1d,0x14a018084c0c1d,0x145058084c0c1d,0x28041809640c1d,0x14500409680c1d,0x38088410240c1d,0x60408e8240c1d,0x42008e8240c1d]
set_option maxHeartbeats 0 in
lemma ZkS : Ze Zh ZdY := capStep ZI (Zn 362 30 0 (Zb Zj 33 (unW 0x33c9f33c9f0e081f1b6b0911ef1b9b99b9daf0060e0daf67fdaf01ff811ef33dafa8f70f 5))) (by decide +kernel)
def ZdZ : List Zk := Zo Zg 256 7 [0x380408e8240c1d,0x280418e8240c1d,0x420e8240c1d,0x51c0840240c1d,0x4200840240c1d,0x38040840240c1d,0x28041840240c1d,0x42040240c1d,0x4180a08240c1d,0x41808d8240c1d,0x4180998240c1d,0xa0180884240c1d,0x28180884240c1d,0x6000884240c1d,0x4200884240c1d]
set_option maxHeartbeats 0 in
lemma ZkT : Ze Zh ZdZ := capStep ZI (Zn 362 30 0 (Zb Zj 42 (unW 0x131dfe201ef3131dfeaf131dfe201ef131dfeafe1f10e9c9f040df67f3a33040df040df9001e3111df67f3c9fa1911ef33111dfc9f111df900c9f 8))) (by decide +kernel)
def Zea : List Zk := Zo Zg 256 7 [0x38580884240c1d,0x380884240c1d,0x58808d0240c1d,0x42008d0240c1d,0x4200974240c1d,0x42008b8240c1d,0x4215c08240c1d,0x38055c08240c1d,0x41a4408240c1d,0x248041808240c1d,0x24c041808240c1d,0x20c041808240c1d,0x138041808240c1d,0x250041808240c1d,0x29201808240c1d]
set_option maxHeartbeats 0 in
lemma ZkU : Ze Zh Zea := capStep ZI (Zn 362 30 0 (Zb Zj 18 (unW 0x1c21dfb4f0e90eb4f0b4f0e131df00f6adf2911ef005 3))) (by decide +kernel)
def Zeb : List Zk := Zo Zg 256 7 [0x28a01808240c1d,0x70581808240c1d,0x70046808240c1d,0x120042008240c1d,0xa0042008240c1d,0x70042008240c1d,0x154042008240c1d,0x88042008240c1d,0x13c042008240c1d,0xa02008240c1d,0x28582008240c1d,0x184a00408240c1d,0x18c700408240c1d,0x513c0408240c1d,0x50fc0408240c1d]
set_option maxHeartbeats 0 in
lemma ZkV : Ze Zh Zeb := capStep ZI (Zn 362 30 0 (Zb Zj 15 (unW 0x40f39be201efeaf67f1e9eafb4fc21df91a4feaf 3))) (by decide +kernel)
def Zec : List Zk := Zo Zg 256 7 [0x392008240c1d,0x38a008240c1d,0x184a008240c1d,0x50285808240c1d,0x14380998100c1d,0x14062808100c1d,0x162c0408100c1d,0x516c0408100c1d,0x420088db00c1d,0x14041884400c1d,0x14385808400c1d,0x14042080400c1d,0x14285818400c1d,0x1428051c400c1d,0x14580420400c1d]
set_option maxHeartbeats 0 in
lemma ZkW : Ze Zh Zec := capStep ZI (Zn 362 30 0 (Zb Zj 48 (unW 0xb40df92f1e2df1b40dfb7adf3b40df81f85f0dbc89df192fe6adf1f2df301fda0df6051df603f990dfd811ef81f3b3beafeaf131df8beaf0e5fbeaf131df02911ef0fbc21dfe1f0d9f0 10))) (by decide +kernel)
def Zed : List Zk := Zo Zg 256 7 [0x15380420400c1d,0x14280420400c1d,0x14502804400c1d,0x14045c09780c1d,0x14042009780c1d,0x14380409780c1d,0x1404180a940c1d,0x45c08ac0c1d,0x70041808cc0c1d,0x28041808cc0c1d,0x46808cc0c1d,0x42008cc0c1d,0x380408cc0c1d,0x14065408d80c1d,0x14042008d80c1d]
set_option maxHeartbeats 0 in
lemma ZkX : Ze Zh Zed := capStep ZI (Zn 362 30 0 (Zb Zj 28 (unW 0x342f0e042f67f42f30eb9f42f42f0367f4d4dfa0f0e03b033092f1e2df92f1e2df 5))) (by decide +kernel)
def Zee : List Zk := Zo Zg 256 7 [0x14500408d80c1d,0x1404180a980c1d,0x2804180a580c1d,0x41808848c0c1d,0x42080088c0c1d,0x285818088c0c1d,0x580420088c0c1d,0x280420088c0c1d,0x502804088c0c1d,0x3858088c0c1d,0x14380884640c1d,0x42008c024741d,0x420083c242c1d,0x41808ac402c1d,0x1404203c402c1d]
set_option maxHeartbeats 0 in
lemma ZkY : Ze Zh Zee := capStep ZI (Zn 362 30 0 (Zb Zj 27 (unW 0x81f7bb9f4b373df67b85fe6adf10f5150df81f02911ef50f1e2df150df1150dfb7adffaf150f7c1b92f 6))) (by decide +kernel)
def Zef : List Zk := Zo Zg 256 7 [0x420083cac2c1d,0x28041808c0241d,0x55808c0241d,0x42008c0241d,0x380408c0241d,0x280418083c241d,0x45c083c241d,0x420083c241d,0x3804083c241d,0x14045c083c401d,0x45c083cac1d,0x14041808843c1d,0x14042080083c1d,0x14285818083c1d,0x1428045c083c1d]
set_option maxHeartbeats 0 in
lemma ZkZ : Ze Zh Zef := capStep ZI (Zn 362 30 0 (Zb Zj 57 (unW 0x2ca8f1dc0df6b7adf7b7b6b212c0034d4df81f67f00363bc0df3e0bc0df367f330367f00bc0dfa8f611df00c9f1e0611df367f330367f00611dfa8f77f 8))) (by decide +kernel)
def Zeg : List Zk := Zo Zg 256 7 [0x14580420083c1d,0x14880420083c1d,0x14280420083c1d,0x14502804083c1d,0x143858083c1d,0x42008100d7035,0x42008100cb035,0x4200810309435,0x38040810309435,0x4200810304835,0x38040810304835,0x42010740c3035,0x420102c0c3035,0x38c408100c3035,0x42100100c3035]
set_option maxHeartbeats 0 in
lemma Zla : Ze Zh Zeg := capStep ZI (Zn 362 30 0 (Zb Zj 35 (unW 0xf1fa290dfa3f8b033a355338bf0fad1f05dc0dfe6adfe6adfcb05050a8f2c1e2df2cdc0dff9f 5))) (by decide +kernel)
def Zeh : List Zk := Zo Zg 256 7 [0x42008780c3035,0x380408780c3035,0x4680811403035,0x4200811403035,0x38040811403035,0x4686008103035,0x4206008103035,0x38046008103035,0x4180a100d9035,0x42008100d9035,0x380408100d9035,0x2804180810e435,0x4200810e435,0x38040810e435,0x28041808106c35]
set_option maxHeartbeats 0 in
lemma Zlb : Ze Zh Zeh := capStep ZI (Zn 362 30 0 (Zb Zj 20 (unW 0xf0df8cfb11dfd9f0e8b8cf0ea8cf0eb4f53316f53361f 3))) (by decide +kernel)
def Zei : List Zk := Zo Zg 256 7 [0x42008106c35,0x380408106c35,0x42008100db435,0x38c408100db435,0x42008100c5435,0x500408100c5435,0x4180811405435,0x4186008105435,0x2804180811a435,0x28041808110c35,0x69c0811b80c35,0x4200811b80c35,0x38040811b80c35,0x4680811bc0c35,0x4200811bc0c35]
set_option maxHeartbeats 0 in
lemma Zlc : Ze Zh Zei := capStep ZI (Zn 362 30 0 (Zb Zj 19 (unW 0x97c7c331df9b31df33edfb4f0f0df1f0dfd9f558b0f0df816df33a 4))) (by decide +kernel)
def Zej : List Zk := Zo Zg 256 7 [0x40812a00c35,0x4180812a40c35,0x40812300c35,0x421000a100c35,0x4200810f40c35,0x50040810f40c35,0x42008104c0c35,0x500408104c0c35,0x38092410240c35,0x60408e8100c35,0x42008e8100c35,0x380408e8100c35,0x280418e8100c35,0x420e8100c35,0x51c0840100c35]
set_option maxHeartbeats 0 in
lemma Zld : Ze Zh Zej := capStep ZI (Zn 362 30 0 (Zb Zj 36 (unW 0x3c02df33111df0e3a3111df111df90503e3003911ef09b99b9b7adfe24df0e04b01f0e0905ffb 5))) (by decide +kernel)
def Zek : List Zk := Zo Zg 256 7 [0x4200840100c35,0x38040840100c35,0x28041840100c35,0x42040100c35,0x4180a08100c35,0x41808d8100c35,0x4180a34100c35,0x144180924100c35,0x28180924100c35,0x6a80924100c35,0x4200924100c35,0x38c40924100c35,0x380924100c35,0x58808d0100c35,0x42008d0100c35]
set_option maxHeartbeats 0 in
lemma Zle : Ze Zh Zek := capStep ZI (Zn 362 30 0 (Zb Zj 55 (unW 0xe9cfd9f00f6adf9cfe22df3911ef00b0bf08bc31df009cfe201efae24df9b9cf0afe22df641df9cfe201efe26df0b9cf0afe22df0bf15f29099040df0e3a3040df040df90c02df50c04df0e3 10))) (by decide +kernel)
def Zel : List Zk := Zo Zg 256 7 [0x4200974100c35,0x42008b8100c35,0x4221408100c35,0x38061408100c35,0x41aac08100c35,0x2b0041808100c35,0x2b4041808100c35,0x20c041808100c35,0x138041808100c35,0x2b8041808100c35,0x29c01808100c35,0x29441808100c35,0x70c41808100c35,0x70046808100c35,0x1c0042008100c35]
set_option maxHeartbeats 0 in
lemma Zlf : Ze Zh Zel := capStep ZI (Zn 362 30 0 (Zb Zj 16 (unW 0xb4f421df92a3f470df0af2421dfb4f0e90eb4f0b4f 3))) (by decide +kernel)
def Zem : List Zk := Zo Zg 256 7 [0x144042008100c35,0x70042008100c35,0x154042008100c35,0x88042008100c35,0x1c4042008100c35,0x1442008100c35,0x28c42008100c35,0x25d440408100c35,0x18c700408100c35,0x51c40408100c35,0x50fc0408100c35,0x39c008100c35,0x394408100c35,0x25d4408100c35,0x5028c408100c35]
set_option maxHeartbeats 0 in
lemma Zlg : Ze Zh Zem := capStep ZI (Zn 362 30 0 (Zb Zj 36 (unW 0xafa21df0af9cf0af8b0af8b8b3911ef8bfb0af9cfd9f08b03911effb421df15fd9f00531dfa9be201ef121df0af4911ef1af1e90af 7))) (by decide +kernel)
def Zen : List Zk := Zo Zg 256 7 [0x70041808780c35,0x28041808780c35,0x46808780c35,0x42008780c35,0x380408780c35,0x42008c0107435,0x420083c102c35,0x28041808c01035,0x55808c01035,0x42008c01035,0x380408c01035,0x280418083c1035,0x45c083c1035,0x420083c1035,0x3804083c1035]
set_option maxHeartbeats 0 in
lemma Zlh : Ze Zh Zen := capStep ZI (Zn 362 30 0 (Zb Zj 50 (unW 0xbc0df1e05911ef00bc0df36911efa035911ef0bc0dfa8f611df00d9f0e0611df3a030611dfa8fc04df61f160dfd9f561f558b561f0e3a361f1e361f61f 8))) (by decide +kernel)
def Zeo : List Zk := Zo Zg 256 7 [0x14500408100e61,0x28041808100e39,0x14046808103149,0x14042008103149,0x14380408103149,0x14041808105549,0x41808103129,0x28041808100d29,0x42008100d29,0x380408100d29,0x42010743096,0x420ac102c32,0x4209c102c32,0x4680810d432,0x4200810d432]
set_option maxHeartbeats 0 in
lemma Zli : Ze Zh Zeo := capStep ZI (Zn 362 30 0 (Zb Zj 47 (unW 0xb60001ff15f3b60001ff15f3a911ef63fadf39911ef4b3fadf3560001ffac9f373dfdaf0d9f061e0dafdafcb33aadafa8f1e60e18911ef2916df5331bfa8f7911ef 9))) (by decide +kernel)
def Zep : List Zk := Zo Zg 256 7 [0x38040810d432,0x45c08ac1032,0x558081074e6,0x420081074e6,0x3804081074e6,0x4180810f4e6,0x15404180810e6,0x4180810d456,0x41808116456,0x4180810f5a6,0x50040811640e,0x145821c808100d,0x28c4190008100d,0xc404210008100d,0x38c50008100d]
set_option maxHeartbeats 0 in
lemma Zlj : Ze Zh Zep := capStep ZI (Zn 362 30 0 (Zb Zj 40 (unW 0x921df0b00921dfe22df03911efd9f0e0921df9be24df3911ef921df0be26dfb7adf2af170001ff77fc811ef7911ef7911ef3bf16fc811efc811ef373dfe811efc911ef373dfb911ef6b9feecdfb60001ff2bf5 11))) (by decide +kernel)
def Zer : List Zk := Zo Zg 256 7 [0x1438588008640d,0x420ac40102e,0x45c08ac4012]
set_option maxHeartbeats 0 in
lemma Zlk : Ze Zh Zer := capStep ZI (Zn 362 30 0 (Zb Zj 10 (unW 0xe911ef63b9fc02dfeecdfd911ef77f3fadf10f 3))) (by decide +kernel)
set_option maxRecDepth 16384 in
def Zui : List Zk := ((((Zho ++ (Zhp ++ Zhq)) ++ ((Zhr ++ Zhs) ++ (Zht ++ Zhu))) ++ ((Zhv ++ (Zhw ++ Zhx)) ++ ((ZdY ++ ZdZ) ++ (Zea ++ Zeb)))) ++ (((Zec ++ (Zed ++ Zee)) ++ ((Zef ++ Zeg) ++ (Zeh ++ Zei))) ++ (((Zej ++ Zek) ++ (Zel ++ Zem)) ++ ((Zen ++ Zeo) ++ (Zep ++ Zer)))))
set_option maxRecDepth 16384 in
lemma Zq : Ze Zh Zui := (Za (Za (Za (Za Znn (Za Zno Znp)) (Za (Za Znq Znr) (Za Zns Znt))) (Za (Za Znu (Za Znv Znw)) (Za (Za ZkS ZkT) (Za ZkU ZkV)))) (Za (Za (Za ZkW (Za ZkX ZkY)) (Za (Za ZkZ Zla) (Za Zlb Zlc))) (Za (Za (Za Zld Zle) (Za Zlf Zlg)) (Za (Za Zlh Zli) (Za Zlj Zlk)))))
def Zhy : List Zk := Zo Zg 256 8 [0x14280408100c4899,0x14280408100c3099,0x14280408100c5499,0x140408100c5499,0x14280408102c0c99,0x14280408104c0c99,0x140408104c0c99,0x28040810240c99,0x1428040864100c99,0x14fc0408100c99,0x15080408100c99,0x14880408100ebd,0x14041808100c5561,0x14041808104c0d61,0x2804180810240d61]
set_option maxHeartbeats 0 in
lemma Znx : Ze Zh Zhy := capStep Zq (Zn 362 423 0 (Zb Zj 136 (unW 0x7c144c231ef0e043e0401e423f470f13f426f87c26f46475f445b2e4db13f4ba0df86400fba0df3131ef445b1e420f6461b6bad5dfacf20fb231ef9b7c69b7c01f9b5d00f3131ef3e6d91f91f9bddf5da231ef91f9231ef25f531df41b1b91f1bac3131efad5df990df4bf1e8d1131ef1131ef8d8d20f9231ef1b1131ef20f5a7df1b73f1131ef24f24f624f851df8231ef8625f851df41b1b60f7c7b2e87f2131ef2131ef87f20f8231ef3131ef2131ef7bfdf1131ef20f63131efacf481f 24))) (by decide +kernel)
def Zhz : List Zk := Zo Zg 256 8 [0x14042008100d61,0x14500408100d61,0x2804180810240ec1,0x41808100d81,0x28041808100d81,0x14046808100c30c9,0x14042008100c30c9,0x14042008102c0cc9,0x4200810240cc9,0x1458180884100cc9,0x14042008b8100cc9,0x140421c808100cc9,0xbc042008100cc9,0x14582008100cc9,0x4200810240e65]
set_option maxHeartbeats 0 in
lemma Zny : Ze Zh Zhz := capStep Zq (Zn 362 423 0 (Zb Zj 119 (unW 0x9b1d1da7b8df1331efa8c2ea8c1d1d33af0331ef1b481ff231ef263dfa8c41d1d33afe231ef30e41d3afa03df1d3af243af009b1d1d3afe231ef3a8c0e33af5a9df1d33af33af34b1e45bf844003f47b02433f404077f480040104041e11e08020e017cd231ef426f87c26f3e4a8c41d1d332e4 15))) (by decide +kernel)
def ZhA : List Zk := Zo Zg 256 8 [0x41808100c30f9,0x41808102c0cf9,0x418099c100cf9,0x41808b8100cf9,0x41a3c08100cf9,0x42008100cf9,0xbc042008100cf9,0xa8042008100cf9,0x14280408104c0e69,0x140408104c0e69,0x14046808100c307d,0x14042008100c307d,0x14380408100c307d,0x14042008106c7d,0x14380408106c7d]
set_option maxHeartbeats 0 in
lemma Znz : Ze Zh ZhA := capStep Zq (Zn 362 423 0 (Zb Zj 164 (unW 0xf0ff0f82b0e523f2e2b8c8d1f331e82bc231ef7331ef7331ef9bddf06331ef4331ef1e02b0ad5dfb51df08d5331ef8d20f4331ef1d0df0e41d461d3af3331ef343a449b4c4f9ba63a3a9b0e49b49b4c4f3649b4c4f300f334a4a81fa3a3a001d01d097f61e0207b3df6bf002331ef600c4f42e012e0600c4f40e05c01ef5c01ef005801ef5801ef11e06a1fd4f0e0c4f40010102801ef00bd61140c4f4e9f97f0e10102 21))) (by decide +kernel)
def ZhB : List Zk := Zo Zg 256 8 [0x14041808100c547d,0x14045c08102c0c7d,0x14042008102c0c7d,0x14380408102c0c7d,0x14280418102c0c7d,0x14045c102c0c7d,0x140420102c0c7d,0x143804102c0c7d,0x14041808104c0c7d,0x2804180810240c7d,0x4200810240c7d,0x38040810240c7d,0x4209008100c7d,0x38049008100c7d,0x1470041808100c7d]
set_option maxHeartbeats 0 in
lemma ZnA : Ze Zh ZhB := capStep Zq (Zn 362 423 0 (Zb Zj 84 (unW 0x2b8b82b055023f2b2b02b2b88ca331e8e6f5f0df508b023f5500e5e6f38ca2e3e6f2b005bbdf0d95df5a7df1e023fc7edf02e58cdd0df4af35a9dfa4af2e38c05bbdf05a7dfd95df0c7edf01e3dd0dfdd0df02bfc50e32bc231ef 12))) (by decide +kernel)
def ZhC : List Zk := Zo Zg 256 8 [0x1488041808100c7d,0x143a6c08100c7d,0x14042080100c7d,0x14380480100c7d,0x1404200a180c7d,0x1438040a180c7d,0x14042008121c7d,0x14380408121c7d,0x2804180810240dcd,0x4200810240dcd,0x38040810240dcd,0x41808100c30a5,0x41808106ca5,0x41808102c0ca5,0x4190008100ca5]
set_option maxHeartbeats 0 in
lemma ZnB : Ze Zh ZhC := capStep Zq (Zn 362 423 0 (Zb Zj 174 (unW 0x1d01d0884131ef4131ef0e020e04ba1fd4f0e031f2b00101004131ef0062b88de0df688be1222b8821e1672f117d031f2b1bf81010295fe11df52f8b08b8bb8fd231ef023f8b08b8b95faa95f8bfe331ef1ea95fd231ef409df8b8b82b0e523f23f5d331efd331ef2b2b7bf7bf2bc231ef2b2b8c8a0e3c331efc331ef8b331efa331ef7331ef888b8b82b1e523f0e2b9331ef2b8c8a1e388331ef83e023f2b2b9331ef2b8c8a1d83388331ef88b2b8b82b0e523f2e2b7bf7bf2b2b0 24))) (by decide +kernel)
def ZhD : List Zk := Zo Zg 256 8 [0x4209008100ca5,0x38049008100ca5,0x4204408100ca5,0x38044408100ca5,0x1f4041808100ca5,0x28041808100ca5,0x42008100ca5,0x380408100ca5,0x140418081031d1,0x14042008100dd1,0x14380408100dd1,0x41808100da1,0x1428041808100ec5,0x41808240c30dd,0x14042008100c30dd]
set_option maxHeartbeats 0 in
lemma ZnC : Ze Zh ZhD := capStep Zq (Zn 362 423 0 (Zb Zj 235 (unW 0x7b4431ef6cb12cb4c5d61f4c4c22117c3431ef62b080688001010100e1a0f0e11e080c8f0e01810df080e8fbdf2b5810df023f2b2431ef52b2b02b8c8610df510df33881431ef30e82bc8f7fbdf87fbdf1171170431ef0431ef131f0e2b33f02b0033f02b02b31f502ba7f5008b6b0e0f0f0e08b31f831f8d6f3d6f831f83d3d6f831f8a7f336ba8a8d1f3d1f3a31f0e82b5bf881003f100f0213f08609f0df0101df13fdb1e02000e2b33f02b82b5a1fd4f02b62b58bf0f088d6f88f331ef35ff131ef382bf83d1f82b0033f0031f02b1e050031fad6f831f87f0df3a3a 28))) (by decide +kernel)
def ZhE : List Zk := Zo Zg 256 8 [0x14380408100c30dd,0x41808240cdd,0x1470041808100cdd,0x1428041808100cdd,0x14046808100cdd,0x14042008100cdd,0x14380408100cdd,0x41808100c312d,0x41808100d2d,0x14045c082c0c1d11,0x140420082c0c1d11,0x143804082c0c1d11,0x140418084c0c1d11,0x28041808240c1d11,0x42008240c1d11]
set_option maxHeartbeats 0 in
lemma ZnD : Ze Zh ZhE := capStep Zq (Zn 362 423 0 (Zb Zj 148 (unW 0xd21df8c3a5d4df7431ef373f3ad9ad3a7f3250dfa3d21df5d4df7b1150001ffad650df9d5df1afaded0001ffbcf59d5dffc0dfadd20001ff639d5dff1fad3639d5df6c0dfade42df6b42f0cb0db42f260df001010102e11e02020e016cb11cb03d42f4c4c101028b02f360df68b556431ef8b02f2e58c02fa6a302f4af4431ef3a2e302f36a34431ef7373302f66431ef4801ef02f00f5431ef6b61f060dfcb160dfdb61f060df3e25e128e1b7f02f 22))) (by decide +kernel)
def ZhF : List Zk := Zo Zg 256 8 [0x380408240c1d11,0x28041808100c35d5,0x42008100c35d5,0x380408100c35d5,0x14045c082c0c1ced,0x140420082c0c1ced,0x143804082c0c1ced,0x142804182c0c1ced,0x14045c2c0c1ced,0x1404202c0c1ced,0x1438042c0c1ced,0x140418084c0c1ced,0x28041808240c1ced,0x42008240c1ced,0x380408240c1ced]
set_option maxHeartbeats 0 in
lemma ZnE : Ze Zh ZhF := capStep Zq (Zn 362 423 0 (Zb Zj 136 (unW 0x31dfe31df8b055099557de31df508b55031df8ca33ddb33a33031df9bf6d01af40f8d3e0500e53b8c1e0dfa1e3ac38c1e00e301e0df288df1e0df085f5fc0dfac4b3f1f4b336c0dfaf1dfac521df931df52f8b521dfa5f08b0ad9ad8b12f931df8b014f8b50521df0ea73faad9adaa7fa32d521df7b2dc2dfadd21dfd31df8bd21df5052f55d4df7431ef0ad9ad512fd31df50522df5950df8b5 20))) (by decide +kernel)
def ZhG : List Zk := Zo Zg 256 8 [0x28041808100c35d9,0x42008100c35d9,0x380408100c35d9,0x140418084c0c1e21,0x28041808240c1e21,0x28041808100c36c9,0x41808240d701d,0x140420082c0cb01d,0x41808240cb01d,0x14042008100cb01d,0x140418083cb01d,0x418082430941d,0x41808740c941d,0x28041808240c941d,0x42008240c941d]
set_option maxHeartbeats 0 in
lemma ZnF : Ze Zh ZhG := capStep Zq (Zn 362 423 0 (Zb Zj 123 (unW 0x36f36f4b36fdb34faa131efa9b936fa72faa36f04c34f2006b0cb34f0a131ef8cb8ff6f012e00e64c34f2a131ef28431ef0e212062e02c2c1e081f07b009fb2e04b0f91df00990e07cec2df6d7c9bf6d11af802df8d821df0bf52f8b08b8b7b3df6bf0998b8b7d0bf8b05058b821dfa7b5dfd131efa3ddbaa32d3a821df6bfec2df6d 17))) (by decide +kernel)
def ZhH : List Zk := Zo Zg 256 8 [0x380408240c941d,0x140418082c30481d,0x418082430481d,0x140420081030481d,0x143804081030481d,0x140420082c0c481d,0x28041808240c481d,0x42008240c481d,0x380408240c481d,0x1404180840481d,0x142804180864481d,0x1404200864481d,0x1438040864481d,0x4180825500c301d,0x4180824740c301d]
set_option maxHeartbeats 0 in
lemma ZnG : Ze Zh ZhH := capStep Zq (Zn 362 423 0 (Zb Zj 111 (unW 0x9df6f80fb30001ff1b1ff6f101cb0001ff7431ef011f0e0cb0050e08c11f311f6b00f3a0e311f4b67b53bdf7b6be4f6626e1c7f006090e053e0c7f8cc7f7d339b9c7f372f3a33c7f4c10cb0e36dc556cb33664c218431ef22e14b1e136f0e0abf34f0a131ef90e0a5f1e0 14))) (by decide +kernel)
def Zes : List Zk := Zo Zg 256 8 [0x41808242c0c301d,0x140420102c0c301d,0x140468082c0c301d,0x14045c082c0c301d,0x140420082c0c301d,0x143804082c0c301d,0x142804182c0c301d,0x1404202c0c301d,0x140418084c0c301d,0x4680810240c301d,0x4200810240c301d,0x38040810240c301d,0x4188008240c301d,0x58041808240c301d,0x70041808240c301d]
set_option maxHeartbeats 0 in
lemma Zll : Ze Zh Zes := capStep Zq (Zn 362 423 0 (Zb Zj 67 (unW 0x80fa431efef0001ff300001ff04ccf0001ffa4f01d40f1590dfbdb3f95070f7d3560001ff4c34c8131ef8dd0f8c680dff1ff1fd40001ff9431efab8b0001ffabf1fa7f3680df6c680dfdc9cac9c14fababf1f05faccdf1fabab40f2af336c0001ff80f1a2f10 13))) (by decide +kernel)
def Zet : List Zk := Zo Zg 256 8 [0x28041808240c301d,0x46808240c301d,0x42008240c301d,0x380408240c301d,0x14385808100c301d,0x14042080100c301d,0x41808cc0c301d,0x14042008780c301d,0x14380408780c301d,0x140418082cb4301d,0x4180824b4301d,0x1404680810b4301d,0x1404200810b4301d,0x1438040810b4301d,0x140418083c2c301d]
set_option maxHeartbeats 0 in
lemma Zlm : Ze Zh Zet := capStep Zq (Zn 362 423 0 (Zb Zj 102 (unW 0x64bffaf2c10dbc90df01f57bf4b7b3cb3661126214b16dc02f7bab63b1df12cb0552df42f4c4c201016f1f3d7fdcccf57bf080fbdbd80fcbfe8f9980f80fbd08b0b3f40f0580f8131ef8c3bfcbf8131ef3a1df232df9bad7f72f050001ffbbf380fd8f310001ff4c8f0001ff4ca4c050001ffdf0001ff380f8131ef6d 16))) (by decide +kernel)
def Zeu : List Zk := Zo Zg 256 8 [0x14041860082c301d,0x14041808e0301d,0x418600824301d,0x4189c0810301d,0x140468600810301d,0x140420600810301d,0x143804600810301d,0x140418082c0d301d,0x4188008240d301d,0x41808240d301d,0x14042008100d301d,0x14380408100d301d,0x4180824e41d,0x140418082c6c1d,0x41808246c1d]
set_option maxHeartbeats 0 in
lemma Zln : Ze Zh Zeu := capStep Zq (Zn 362 423 0 (Zb Zj 108 (unW 0x4b09fee0df7b1f0df3d09fee0df3e2ee17b53bdf7b6bdbf62ec63e14bf8f811df7bb11df4bf8f811df2e2f6f00fe26ecad57bad36220001ff100e0001ff0ad9adfb1120e011d0ad1ad16b6b07f41f50e6bb3f36b6bb3f36a0ff70df4b2175f62e163d00f12621164b7b216b2e17b3d0001ff1 15))) (by decide +kernel)
def Zev : List Zk := Zo Zg 256 8 [0x1428041808106c1d,0x14042008106c1d,0x14380408106c1d,0x140418082c0d341d,0x41808240d341d,0x58041808240d341d,0x14042008100d341d,0x14385808100d341d,0x140418082c0c541d,0x140418084c0c541d,0x4180810240c541d,0x41808240c541d,0x28041808240c541d,0x14042008100c541d,0x14500408100c541d]
set_option maxHeartbeats 0 in
lemma Zlo : Ze Zh Zev := capStep Zq (Zn 362 423 0 (Zb Zj 103 (unW 0x624f7c7b5b369131ef6dbd00f9131ef4c4b4c54f0994cfb0b1206b014c910b431ef8d6c6cac6c6bcfcbfdf57bf7bf7bad37431efb331ef69131efadd31df130001ff9131ef4c1010ad9adfb550001ff4c20e011adbf0001fff0f44f45f5df0f544f45fec541f0e58c44fd1f6bd1f3be0df44f6b41f1e344f64b45f7e0001ff 16))) (by decide +kernel)
def Zew : List Zk := Zo Zg 256 8 [0x1404180810b4541d,0x140418600810541d,0x1428041808110c1d,0x140418082d140c1d,0x1404182d140c1d,0x4180825140c1d,0x1405f80811140c1d,0x1404200811140c1d,0x1438040811140c1d,0x4180825500c1d,0x1404680811500c1d,0x1404200811500c1d,0x14040811fc0c1d,0x1404180812400c1d,0x14040811940c1d]
set_option maxHeartbeats 0 in
lemma Zlp : Ze Zh Zew := capStep Zq (Zn 362 423 0 (Zb Zj 95 (unW 0xb20001ff00261df0e03c142dfa40001ff9c0507bf7bf0f431eff431ef06d51df5b6a3051df720001ffad0001ff3c3367b04b0e0fb010e010e431efd431ef7431ef6d51df05b4b7b4b00f6d30001ff04c0001ff0994bfb208431ef110010e07b3b0c431ef004bac17c64b45f0e611f0001ff751df1 15))) (by decide +kernel)
def Zex : List Zk := Zo Zg 256 8 [0x140420082cb40c1d,0x2804180824b40c1d,0x4200824b40c1d,0x38040824b40c1d,0x14041809a80c1d,0x420081024740c1d,0x2804180824740c1d,0x5580824740c1d,0x4200824740c1d,0x38040824740c1d,0x4200810242c0c1d,0x28041808242c0c1d,0x45c08242c0c1d,0x42008242c0c1d,0x380408242c0c1d]
set_option maxHeartbeats 0 in
lemma Zlq : Ze Zh Zex := capStep Zq (Zn 362 423 0 (Zb Zj 155 (unW 0xa2f0e0990e00b1e05af052e0a2f8ca432df9bab1f0b1df40f662df30a1df3f1f590df0a2f8c2e06031e0a2f20f0b6d633b1f0e0b8ff6f0990e00b0e0abf052e0b1f8c8bf7131efa332df9b40f5a1df7d562df3f91dfaf1f711df0b1f8cb8f5231ef1e060a1e0b1f20f409df0b6ddf0001ffa8bf33b603b00e3b0e21df0e05de21df1e0b5f00f40001ff005d4df7431ef0e21df8c39b93de21df33b5f2dae21dfd40001ff35d4df7431ef3e21df077f55f4bf5d4df5db5fcc0001ff39d5df 24))) (by decide +kernel)
def Zey : List Zk := Zo Zg 256 8 [0x14041808402c0c1d,0x14041809782c0c1d,0x41808ac2c0c1d,0x14045c083c2c0c1d,0x140420083c2c0c1d,0x143804083c2c0c1d,0x418088c2c0c1d,0x14045c08642c0c1d,0x14042008642c0c1d,0x14380408642c0c1d,0x14041808842c0c1d,0x140418842c0c1d,0x14041808d02c0c1d,0x1404195c082c0c1d,0x14042080082c0c1d]
set_option maxHeartbeats 0 in
lemma Zlr : Ze Zh Zey := capStep Zq (Zn 362 423 0 (Zb Zj 91 (unW 0x1def0001ffad16ac3b114bdfdb02e0dfae0dfcb6b0e03b7fbdf08fbdf01d00cbcb100001ff21ac3b472df3b03b11f10f54bcb303060050fe7f1e01012e03b2c51f063b0001ff46f230001ff0e0d10001ff00252df5c0df1e0d56dfab1df01012e0ad0e0001ff01ee1dfaccd01 14))) (by decide +kernel)
def Zez : List Zk := Zo Zg 256 8 [0x4189c082c0c1d,0x14045c60082c0c1d,0x14042060082c0c1d,0x14380460082c0c1d,0x41890082c0c1d,0x14045c44082c0c1d,0x14042044082c0c1d,0x14380444082c0c1d,0x15200418082c0c1d,0x14a00418082c0c1d,0x14700418082c0c1d,0xbc0418082c0c1d,0x14a018082c0c1d,0x14285818082c0c1d,0x1504045c082c0c1d]
set_option maxHeartbeats 0 in
lemma Zls : Ze Zh Zez := capStep Zq (Zn 362 423 0 (Zb Zj 83 (unW 0x313e0df3f1df3b7f0001ff9d28cdf2af4b20f285f7b3e102801ef01f0e010100ac3bdc6cac6020f3b85f1adb5f3b103bdd0df0fc750001ff5dcf6303550001ff3061e01010e03b07f56af540001ff3030cb0001ff0e02d0001ff1010e0 12))) (by decide +kernel)
def ZeA : List Zk := Zo Zg 256 8 [0x1428045c082c0c1d,0x14580420082c0c1d,0x15040420082c0c1d,0x14880420082c0c1d,0x14a80420082c0c1d,0x14280420082c0c1d,0x14502804082c0c1d,0x143858082c0c1d,0x14280418442c0c1d,0x14045c442c0c1d,0x140420442c0c1d,0x143804442c0c1d,0x41808d40c1d,0x1428041808e00c1d,0x14042008e00c1d]
set_option maxHeartbeats 0 in
lemma Zlt : Ze Zh ZeA := capStep Zq (Zn 362 423 0 (Zb Zj 115 (unW 0x8cfbf0cfa31b0cacfbf040001ff8131efab1e3fbf20f4a0001ff3b3ba50001ff6c4bf7f07b03c0001fff7ff7f002020100e13bf0e11e010100113e051e08cdd0df30ca62e38c0e030e0dd0df3b20fb50001ff00c3e0df3d01f1df0e00e3b60503e0df0e020f1b6ac19f1bff0001ffebf1d3ac91f972df40fb3f33e0df5f1df1b6ac20f1d0df772df 17))) (by decide +kernel)
def ZeB : List Zk := Zo Zg 256 8 [0x14380408e00c1d,0x14041809ac0c1d,0x14042009dc0c1d,0x4180824f40c1d,0x2804180824f40c1d,0x41808244c0c1d,0x28041808244c0c1d,0x14042008104c0c1d,0x14500408104c0c1d,0x1404180a704c0c1d,0x14041808644c0c1d,0x14041860084c0c1d,0x14041844084c0c1d,0x14fc0418084c0c1d,0x15080418084c0c1d]
set_option maxHeartbeats 0 in
lemma Zlu : Ze Zh ZeB := capStep Zq (Zn 362 423 0 (Zb Zj 89 (unW 0x19d0e0c40001ff03b1011f0b51dfb431ef691f1b7b5b60b6d060099000b0e010e06f6f0b6d012f0531ef0f6f0099000b0010e08c330dfa1bbb0dfa60001ff1b33b603b03b3b00fbf00cf0e03b3b03b7d0001ff9c050e0 11))) (by decide +kernel)
def ZeC : List Zk := Zo Zg 256 8 [0x14285818084c0c1d,0x142805e0084c0c1d,0x1405e0084c0c1d,0x14280420084c0c1d,0x140420084c0c1d,0x14502804084c0c1d,0x145004084c0c1d,0x1428041809680c1d,0x418088410240c1d,0x420800810240c1d,0x7004180810240c1d,0x2858180810240c1d,0x5804200810240c1d,0x2804200810240c1d,0x5028040810240c1d]
set_option maxHeartbeats 0 in
lemma Zlv : Ze Zh ZeC := capStep Zq (Zn 362 423 0 (Zb Zj 75 (unW 0x7c69b919f372f9ba4f9b31a4f10b910bd1da2f36191d01020663b3b9131ef8d91f91f531df1b1b91fac8d990df531df8d61b8c8d1af1b8d0cac8131ef31af8d19f1b008d0e0b51df08d1d0df7b902df3b 11))) (by decide +kernel)
def ZeD : List Zk := Zo Zg 256 8 [0x38580810240c1d,0x41808e8240c1d,0x4180840240c1d,0x2804180918240c1d,0x4200918240c1d,0x38040918240c1d,0x2804180864240c1d,0x4200864240c1d,0x38040864240c1d,0x4180884240c1d,0x5804180884240c1d,0x41808d0240c1d,0x4180974240c1d,0x41808b8240c1d,0x4195c08240c1d]
set_option maxHeartbeats 0 in
lemma Zlw : Ze Zh ZeD := capStep Zq (Zn 362 423 0 (Zb Zj 223 (unW 0x72f7d0ad9adfb62021101102331ef600992e012e02331ef600992e011e0bd654f0994bfb2011017b1a4fdbe31df131dfcb6b11cb099a0ffb1d0208fbdf14c1d001f4f340df9f4f50b055cb340dff4f500e50f4f39b9f4f36b41f38c3a0e3f4f16b0b5dc5f411df9c5f50b055cb8f4df8bc5f534f0a131ef50550c5f39b9c5f36b75f38c334faa131ef2d0e3c5f17d0b00f34f7b7b6bf30df960001ff05f0996bfb2202e12100e17b7b6b011df560001ff2bf0996fb8f4df2202e134f2a131ef100e15a4fc02df500b00500505007bf 26))) (by decide +kernel)
def ZeE : List Zk := Zo Zg 256 8 [0x2804188008240c1d,0x4208008240c1d,0x38048008240c1d,0x2804186008240c1d,0x4206008240c1d,0x38046008240c1d,0x280418f008240c1d,0x420f008240c1d,0x3804f008240c1d,0x2804184408240c1d,0x4204408240c1d,0x38044408240c1d,0x120041808240c1d,0xa0041808240c1d,0x70041808240c1d]
set_option maxHeartbeats 0 in
lemma Zlx : Ze Zh ZeE := capStep Zq (Zn 362 423 0 (Zb Zj 208 (unW 0x97d9fbbd8f01ef0b1bddb20bd14ca431ef012af941f9fb77fe31dfeafe31df0be31df00fe31df14f20221e100e1adad9fb43fd31dfc21dfe9fd7f00fad0001ff202110119e6f50b05e6f5f0df8b0561e50e6f39b9dd8ca361e3e6f10b0b7d995f8b0b08b95fe11df8bb8ff6f0568ba5f8b05095fa9b9dd95f8bf7131efa36aa2d3a95f20b0bf6f409df940001ff908f50b0508f9a0df9a0df57af50340001ff5505508f39b9dd8c37af3a08f340001ff8131ef1e308f10b0b20f3a0001ff64f0590df00b00590df3e0510001ff00590dfce0001ff1d9b1d9dd8c2db1fa312f8c0001ff1531ef3590df010b20f 30))) (by decide +kernel)
def ZeF : List Zk := Zo Zg 256 8 [0x154041808240c1d,0x88041808240c1d,0x13c28041808240c1d,0xfc28041808240c1d,0x1e428041808240c1d,0x10828041808240c1d,0x13c041808240c1d,0xa01808240c1d,0x28581808240c1d,0x58042008240c1d,0x104042008240c1d,0x17c042008240c1d,0xa8042008240c1d,0x28042008240c1d,0x50280408240c1d]
set_option maxHeartbeats 0 in
lemma Zly : Ze Zh ZeF := capStep Zq (Zn 362 423 0 (Zb Zj 153 (unW 0x9b6d7ca40001ff9b6d1e0001ff020001ff6d41f7c6af99b9dd9b9b19f3531ef9baba0001ff9b8c3420001ff8131efcb3f9f9601df9b1d361da8c1e39021df9b1da61d7b8df2531efa8c3a2d3a9db0df9b33bf3a8c339a4fa4f9ba4f05f660001ff0e0001ff2d9ba8c3a20001ff31fcf1a4f4a0001ffa4f5bfecfa7f20b143feaf941df64fecf6eaf941df3e2ee10fb04d0001ff0e04c7c4b7cf6f420001ff1b0001ff050001ff9131ef5d909005bf0b0060e011e0909005bf0b00332df0e011e0 25))) (by decide +kernel)
def ZeG : List Zk := Zo Zg 256 8 [0x385808240c1d,0x14051c0840100c1d,0x1404200840100c1d,0x1438040840100c1d,0x1428041840100c1d,0x14042040100c1d,0x14041808d8100c1d,0x280418088c100c1d,0x420088c100c1d,0x3804088c100c1d,0x1404180998100c1d,0x14a0180884100c1d,0x1428180884100c1d,0x1406000884100c1d,0x1404200884100c1d]
set_option maxHeartbeats 0 in
lemma Zlz : Ze Zh ZeG := capStep Zq (Zn 362 423 0 (Zb Zj 156 (unW 0x1cf7b11ef2d3b7f950001ff1b1b1cf7c7cb7f950001ff8e0df661df1cf7b11efb7f950001ff3b1b1cf27cb7f230001ff85f56f7a0001ffbb75b29f3b3b50f00500c3f0050090050e050f8c3050df350f3850001ff39a9332d50f10c3f0b5bae0001ff73b810001ff8ccd3b7fa33a40df3cd30cfa33810001ff1e3cd9e0001ff1d0f810001ffcd5b3b9e0001ffd0f553b0810001ff9bf34c0001ff3ac33810001ff39e0001ff33ac3a00001ff0dd1ea4f066c0001ff8b000b08b05a4f07a0001ff57c0001ff500b131ef505005 26))) (by decide +kernel)
def ZeH : List Zk := Zo Zg 256 8 [0x1438580884100c1d,0x14380884100c1d,0x14058808d0100c1d,0x14042008d0100c1d,0x14042008b8100c1d,0x1404215c08100c1d,0x1438055c08100c1d,0x14041a4408100c1d,0x2804189c08100c1d,0x4209c08100c1d,0x38049c08100c1d,0x2804189008100c1d,0x4209008100c1d,0x38049008100c1d,0x1648041808100c1d]
set_option maxHeartbeats 0 in
lemma ZlA : Ze Zh ZeH := capStep Zq (Zn 362 423 0 (Zb Zj 117 (unW 0xad9af3b031f0033f0090e050031f8cd6f31f9a975f32d31f003f0b066f0018f006af0e0640001ff9c050e066f8cda0df66f70fa38af66f640001ff8131efab1e366f20f018f2a0001ff830001ff6cad63bad3b603f3bad6ac4bacdcf40fd40001ff6ec01cf561df01cf1cf64f561df15f1cf3dd00001ff03b85f3b8fbdf6c0001ff561df1cf01b56f08b5e12df85f03b00 19))) (by decide +kernel)
def ZeI : List Zk := Zo Zg 256 8 [0x164c041808100c1d,0x1538041808100c1d,0x16c28041808100c1d,0x14c28041808100c1d,0x1650041808100c1d,0x1429201808100c1d,0x1428a01808100c1d,0x1470581808100c1d,0x1470046808100c1d,0x1520042008100c1d,0x14a0042008100c1d,0x1470042008100c1d,0x1488042008100c1d,0xbc042008100c1d,0x153c042008100c1d]
set_option maxHeartbeats 0 in
lemma ZlB : Ze Zh ZeI := capStep Zq (Zn 362 423 0 (Zb Zj 65 (unW 0xabf8d8c9b9a99bc4f740001ff32d5b4b8d91f5baaf250001ff24f5b7c61b251dfad7c61b5b6ecec7ccf6dc7c9bfc50001ff3b77c63bad860001ff3b7c0b003f9b0001ff060001ff018f9131ef5b4b3bd0f5b822df3bd51df 11))) (by decide +kernel)
def ZeJ : List Zk := Zo Zg 256 8 [0x14a02008100c1d,0x1428582008100c1d,0x1584a00408100c1d,0x158c700408100c1d,0x14513c0408100c1d,0x1450fc0408100c1d,0x14392008100c1d,0x1438a008100c1d,0x1584a008100c1d,0x1450285808100c1d,0x418088db00c1d,0x1404188008400c1d,0x1458041808400c1d,0x1538041808400c1d,0x1428041808400c1d]
set_option maxHeartbeats 0 in
lemma ZlC : Ze Zh ZeJ := capStep Zq (Zn 362 423 0 (Zb Zj 117 (unW 0xcdd0f63b6c6ccd6c3dd0f6c601fcb6b85f01d6b1003d8ca76dff6f4531ef0050f50f0e01012e07c6b0001ffb40001ff1b8b7c1cffb0001ff8b57c661df661df5240001ff7c1e5053c7c1cffb0001ff8b57c3b85f3be30001ff0e5003c7cdbfb0001ff8b57c3bbcf3ba30001ff55f431ef07431efa0f0b0001ff150001ffba0df68d03f6ecec68e0df661df31b7b11ef61b8c7cabfa3251df7ccf1df33 20))) (by decide +kernel)
def ZeK : List Zk := Zo Zg 256 8 [0x14051c08400c1d,0x14042008400c1d,0x14380408400c1d,0x14280418400c1d,0x140420400c1d,0x1404188009780c1d,0x14041809780c1d,0x14880418083c0c1d,0x14045c083c0c1d,0x41808cc0c1d,0x1470041808780c1d,0x1428041808780c1d,0x14046808780c1d,0x14042008780c1d,0x14380408780c1d]
set_option maxHeartbeats 0 in
lemma ZlD : Ze Zh ZeK := capStep Zq (Zn 362 423 0 (Zb Zj 223 (unW 0x8b02f360df60502f3b3b59c8b02f3e58c02fa6a31b02fabab3a3e302f36a3d50dfab73773302f6d0f3b6c02f00fdcdc6b42f0cb0db42f260df002020102e11e01010e018c2c3252df0300ccd303032c38c1df3032c03b3b106db03bad102e1c431ef01d00a39fa8ccdcd92fcda39f6a40df339fa3ab3abab3ab39fa36b392f372f3ab3353bdfd0fcddb92fd0f5bfd0f6c40df6cc40df14b6cd0f53bdfcd92fcdd0fd0f0cdcd3b3bd0fd40dfcd0e9c5d40df72f59c8ccda39f3da40df39f1b39fabab30eab339fcb3ab8ccd53bdf942dfab92fab740df840df740df0eab3740df3ab 29))) (by decide +kernel)
def ZeL : List Zk := Zo Zg 256 8 [0x1428041808d80c1d,0x14041808d80c1d,0x142804180a240c1d,0x41880088c0c1d,0x580418088c0c1d,0x280418088c0c1d,0x420088c0c1d,0x3804088c0c1d,0x1404180884640c1d,0x1404208008640c1d,0x1438048008640c1d,0x1488041808640c1d,0x153c041808640c1d,0x1428581808640c1d,0x1458042008640c1d]
set_option maxHeartbeats 0 in
lemma ZlE : Ze Zh ZeL := capStep Zq (Zn 362 423 0 (Zb Zj 155 (unW 0xccf15fbcfb60001ff1ccf12f49fd7f0e1f11f03b3b10f00052df0e03df1dfafa0f360001ff37d2111f05f260001ff85f7fbdf110f0e50fc3fc3f050f00c3f08b059c5059c50054b0e050e050e50fd90001ff050dfa050dfa8c50faecf3ab3ab3ab3a4b350f300f3a0e350f650fe7fc3f5bfc3f4b20c3f14c0100f0e7f5d0150df0cb7b4b0028bdf015531ef001d01d0e7f4b0e01c431ef7c6b6c3b6cd0f603bcb1750df6c1750df6ca52df3b6c 22))) (by decide +kernel)
def ZeM : List Zk := Zo Zg 256 8 [0x1428042008640c1d,0x1450280408640c1d,0x14385808640c1d,0x41808c024741d,0x418083c242c1d,0x140420083c102c1d,0x140418083c402c1d,0x418083cac2c1d,0x14280418083c2c1d,0x14045c083c2c1d,0x140420083c2c1d,0x143804083c2c1d,0x41808c0241d,0x418083c241d,0x14280418083c101d]
set_option maxHeartbeats 0 in
lemma ZlF : Ze Zh ZeM := capStep Zq (Zn 362 423 0 (Zb Zj 158 (unW 0x2c20f01f1051f6be5f0cb06be5fe5f101e1002020111e010101106bd5f0cb06bd5fd5f101e100234f020111e0101011002c2e02c2c0e051f3e08c2c6f60001ffaac0dfdb9c0dfac0df3cb8c02c5e02c20f51f17f04bd56df59f00e1f5c0df5e0614f2c73f81f3075f1e040fe5f5e072f8cb8f6531ef1e07dd5f2e08b5ccf6d90001ff05ccf49f49f5642df0ccf0e5e03df0a0f9d1b3bf11f19fa0f9d1bc42df 20))) (by decide +kernel)
def ZeN : List Zk := Zo Zg 256 8 [0x14045c083c101d,0x140420083c101d,0x143804083c101d,0x14041880083c1d,0x14580418083c1d,0x14880418083c1d,0x14280418083c1d,0x14045c083c1d,0x140420083c1d,0x143804083c1d,0x41808100d7035,0x41808100cb035,0x4180810309435,0x28041808100c9435,0x42008100c9435]
set_option maxHeartbeats 0 in
lemma ZlG : Ze Zh ZeN := capStep Zq (Zn 362 423 0 (Zb Zj 253 (unW 0x36f36f4baa9b936fa01fa336f4c20664c21227531ef1e2106009fb2e0600990e02c0051f0a5f00e2c51f51f059c059c59c059cfc0df0e054b0e0505a9c0dfa8c1e2caac0df4b9c0df3aba3ab3ab3ababac0dfa36b32c3cb0e300a8c02c2c0a0db0ab2c2c3603032c375f6c0df2e0303032051f2c62cb2f51f5bf20f2331ef51fdb268df6c10e6cec0df0101f0e02c02c005bf6c0001f015e014bdf0b2fa0f0dc0df07fbdf7fbdfcbcb6b00105531ef2e01d01d0b2fdb00100c431ef02c1e060050051f005050e08c2c0e36a339c0df32c32c0e38c0300f62df1e03030300 28))) (by decide +kernel)
def ZeO : List Zk := Zo Zg 256 8 [0x380408100c9435,0x4180810304835,0x28041808100c4835,0x42008100c4835,0x380408100c4835,0x4180811bc0c3035,0x4180810740c3035,0x41808102c0c3035,0x4680810240c3035,0x4200810240c3035,0x38040810240c3035,0x4190008100c3035,0xc4041808100c3035,0x70041808100c3035,0x28041808100c3035]
set_option maxHeartbeats 0 in
lemma ZlH : Ze Zh ZeO := capStep Zq (Zn 362 423 0 (Zb Zj 114 (unW 0x80fb531ef6de9f80fa531eff60001ffcd0001ff630001ff490df04c9c0001ffa3f201d5d53f1390df27b3dfbd01f98b8b0db4baaa7f4caa4c6a1f80f1a2f110060001ff80f1b1f21012cf29531efc7f052f06acf08531ef90e052e0c7f1a7dfc7f6bacf38531ef39b9c7f300fa32dc7f4cacf10664c1e17531ef0e12136f052f0082df090e0a5f1e0 18))) (by decide +kernel)
def ZeP : List Zk := Zo Zg 256 8 [0x46808100c3035,0x42008100c3035,0x380408100c3035,0x41808780c3035,0x4180811403035,0x4186008103035,0x4190008100d9035,0x41808100d9035,0x4180810e435,0x41808106c35,0x41808100db435,0xc4041808100db435,0x4180810240c5435,0x41808100c5435,0x28041808100c5435]
set_option maxHeartbeats 0 in
lemma ZlI : Ze Zh ZeP := capStep Zq (Zn 362 423 0 (Zb Zj 171 (unW 0x6c531ef6dbd01fc531ef4c64c54f0994cfb0b1106b024c9206b31dfc531efad931df150001ffc531ef4c2020ad9adfb0b0001ff4c10e014b09fee0df7b1f0df4b09fee0dfce13e20e14bf8f811df7bb11df4bf8f811df06fe26840001ff209b0001ff0ad9adfb2110e011d60ad7b3df66161e12660e160e126620001ff11cb4c5d0001ff61f4c4c12280fbd52fbd80f73fd10001ff9980f80fbd0dd0001ff56b072f7d08b80fb531ef75f73fb531efe20001fff60001ff9bdd0001ff370fb3f00f660001ff05fa80fd8fc30001ff4cd7f4cad0001ff34c4c660001ff3a2dfa 28))) (by decide +kernel)
def ZeQ : List Zk := Zo Zg 256 8 [0x4180811b80c35,0x4180811bc0c35,0x2804180811400c35,0x4200811400c35,0x38040811400c35,0x420081024740c35,0x2804180810740c35,0x5580810740c35,0x4200810740c35,0x38040810740c35,0x4200810242c0c35,0x28041808102c0c35,0x45c08102c0c35,0x42008102c0c35,0x380408102c0c35]
set_option maxHeartbeats 0 in
lemma ZlJ : Ze Zh ZeQ := capStep Zq (Zn 362 423 0 (Zb Zj 163 (unW 0xa2f0e0a1fd4f0990e00b0046f053e0a2f35ff131ef31d0001ff9b610001ff7d9e0001ff3110001ffaf1f390df2d0a2fa1fd4f0e06032e0a2f20f5a7df0b6d635faab1fab1f052f00990e00b0012f052e0b1fa1d0001ff9b910001ffdb9e0001ff3410001ffaf1f390df0b1f0e060a1e0b1f20f0b6d0cfaa621df052f003d621df1e012f0660001ff0e0621df39b9db621df3312f3621dfecf3a621df040f55fb3f04b0e0fb0100200431ef9531ef6850001ff029f0990a2dffb107531ef11002 24))) (by decide +kernel)
def ZeR : List Zk := Zo Zg 256 8 [0x419000a100c35,0x4180810f40c35,0x2804180810f40c35,0x41808104c0c35,0x28041808104c0c35,0x418092410240c35,0x421000810240c35,0x7004180810240c35,0x28c4180810240c35,0xc404200810240c35,0x2804200810240c35,0x5028040810240c35,0x38c40810240c35,0x41808e8100c35,0x4180840100c35]
set_option maxHeartbeats 0 in
lemma ZlK : Ze Zh ZeR := capStep Zq (Zn 362 423 0 (Zb Zj 149 (unW 0x7b7b6bf30df960001ff05f0996bfba1fd4f1e103e1202217b7b6b011df560001ff2bf0996fb1e103e120221dda3f6b52f731df008b00b008b08b08b007c69b919fa00f9ba3f321df9ba2a3f631df20b920bd1d76fb1fad131ef6291d0206bf06d4f0b6d06d531ef0d4f0099000b0ad5df11e060b6d060099000b012e01d01d0441df1bf0e0f82df007b3df6bf0 18))) (by decide +kernel)
def ZeS : List Zk := Zo Zg 256 8 [0x2804180918100c35,0x4200918100c35,0x38040918100c35,0x2804180864100c35,0x4200864100c35,0x38040864100c35,0x4180924100c35,0xc404180924100c35,0x41808d0100c35,0x4180974100c35,0x41808b8100c35,0x41a1408100c35,0x2804190008100c35,0x4210008100c35,0x38050008100c35]
set_option maxHeartbeats 0 in
lemma ZlL : Ze Zh ZeS := capStep Zq (Zn 362 423 0 (Zb Zj 223 (unW 0x390df00b00390df052f06e0df1e0400001ff28f007b3df6bf0390df9af1d9b1d9dd76f05f76fa340f682df6390df7b5dfd131efa390df020b20f5e0df6bf5c0001ff6bf72f7d0ad9adfb61021201202331ef600992e012e02331ef600992e011e0bd654f0994bfb1011027b2a3fc31df00db0bf9cfcb6b22cb099a0ffb1d0108fbdf14c1d7b3df6bf00b0bf02f4f340df9f4f50b055cbf4fad5dfad5df55f4f5acf08531ef0e8b0f4f39b9f4f36b41f3ad5dfad5df33acf38531efaa3f4f16b0b5dad5dfad5dfacfc5f411df9c5f50b055cb52f550c5f500e8b0c5f39b9c5f36b75f2e3aa3c5f17d0b1b2df 30))) (by decide +kernel)
def ZeT : List Zk := Zo Zg 256 8 [0x2804186008100c35,0x4206008100c35,0x38046008100c35,0x280418f008100c35,0x420f008100c35,0x3804f008100c35,0x2804184408100c35,0x4204408100c35,0x38044408100c35,0x1c0041808100c35,0x144041808100c35,0x70041808100c35,0x154041808100c35,0x88041808100c35,0x1c428041808100c35]
set_option maxHeartbeats 0 in
lemma ZlM : Ze Zh ZeT := capStep Zq (Zn 362 423 0 (Zb Zj 214 (unW 0x5d831df909005bf0b0060e011e0909005bf0b0072f0e011e097d9fbbd8f01ef0b1bddb10bd14ca531ef022af941f9fb77f0bf0af0bf0b0bf00f0bf14f102210e200e26bfadad9fb43f931df421dfe9fd7f00fabf102120129e6f50b05e6f5f0df0e52f5a1fd4f0560e58b8b0e6f39b9dd52ff331ef35ff131ef3360e3aae6f10b0bd4f52f5a7df6995f8b0b08b95fe11df52f8b500568ba5f8b8b095fa9b9dd3aa361ea95f20b0bdb908f50b0508f9a0df52f55065a5f08ba5f08f39b9dd3308f070001ffb531ef33aa08f10b0b20fd92df 27))) (by decide +kernel)
def ZeU : List Zk := Zo Zg 256 8 [0xfc28041808100c35,0x1e428041808100c35,0x10828041808100c35,0x1c4041808100c35,0x1441808100c35,0x28c41808100c35,0xc4042008100c35,0x104042008100c35,0x17c042008100c35,0xa8042008100c35,0x28042008100c35,0x50280408100c35,0x38c408100c35,0x41808780c35,0x41808c0107435]
set_option maxHeartbeats 0 in
lemma ZlN : Ze Zh ZeU := capStep Zq (Zn 362 423 0 (Zb Zj 178 (unW 0x1f0e0dbd5f2e06b61f060dfcb160df4a0001ff61f060dfde13e21e10dd1ea3f06bbf8b52f00e731df08b0a3fa3f0f9fa5f582df8b00a3f8b1e0001ff08b008b9b6d7c050001ff9b6d0cf040001ff6d41f7c5b0001ff99b9dd9b9b19f3531ef9b343f9b3440001ffb531efcbaf9f9601df9b1d361d3af3331ef0e3aa9021df9b1da61d3aa30ea9db0df9b33bf0e3a9a3fa3f9ba3f05f660001ff0c0001ff321dfa21df321dfa3c00001ffa7af2fcf2a3f4a0001ffa3f5bfecfd40001ff2631df731df631df2ca0001ff43f0af141df64fecf60af141df00fe26bf2e20fb028f831df0e04c7cd4f52f67c240001ffcd2dfc531ef 31))) (by decide +kernel)
def ZeV : List Zk := Zo Zg 256 8 [0x418083c102c35,0x41808c01035,0x418083c1035,0x1428041808100e61,0x14041808103149,0x1428041808100d49,0x14042008100d49,0x14380408100d49,0x41808100d29,0x4200810240d72,0x4200810240cb2,0x140420083c10b2,0x14500408100df2,0x4180810743096,0x4200810243096]
set_option maxHeartbeats 0 in
lemma ZlO : Ze Zh ZeV := capStep Zq (Zn 362 423 0 (Zb Zj 161 (unW 0x3a1df500001ffaf2dfa34fd1f2a1dfaf2df7b6df234fcb6df12940001ff60a1dfe72dff91df400001ff4bf7f07b04bf7ff7f001010100e14b0e11e0202200210fbf1e0d4f6acf08531ef000631ef08cfbf3f131effbfcb1431efacf38531ef30631ef3fbf20f6acf661d4f4b1e1f531ef1620fd4fe531ef6be5f0cb06be5fe5f101e10010d4f1011e020201206bd5f0cb06bd5fd5f101e100101011e02020120072fa1fd4f0e0de2dfe5f3e0 22))) (by decide +kernel)
def ZeW : List Zk := Zo Zg 256 8 [0x38040810243096,0x28041810243096,0x4200810740c96,0x140420102c304a,0x420081024304a,0x3804081024304a,0x2804181024304a,0x1428042010304a,0x1450280410304a,0x1450040810544a,0x14051c0840104a,0x1404200840104a,0x1438040840104a,0x1428041840104a,0x14042040104a]
set_option maxHeartbeats 0 in
lemma ZlP : Ze Zh ZeW := capStep Zq (Zn 362 423 0 (Zb Zj 52 (unW 0x638c92f377cdfa3692f692fa1f77cdf55635f77cdf337af3a1f77cdf33340001ff2a7df43131ef8a1df282df557a1df182df3360e35a1dfaf2df34f8bf34a1df082df8b34ff0f 9))) (by decide +kernel)
def ZeX : List Zk := Zo Zg 256 8 [0x14041808d8104a,0x4201024740c32,0x42010242c0c32,0x140420782c0c32,0x140420104c0c32,0x145004104c0c32,0x28046810240c32,0x28042010240c32,0x50280410240c32,0x4200878240c32,0x38040878240c32,0x28041878240c32,0x42008cc100c32,0x380408cc100c32,0x280418cc100c32]
set_option maxHeartbeats 0 in
lemma ZlQ : Ze Zh ZeX := capStep Zq (Zn 362 423 0 (Zb Zj 28 (unW 0x560001ff2bf42f560001ff2cf291df882df61f191df782df3131efb531efb531ef3131ef8131ef4431ef0b1df482df33fa1df900001ffaf2dfa8bf34c0001ff2a7df 9))) (by decide +kernel)
def ZeY : List Zk := Zo Zg 256 8 [0x140420b8100c32,0x4689008100c32,0x4209008100c32,0x38049008100c32,0xbc046808100c32,0xbc042008100c32,0x28041890100c32,0x14c280418100c32,0x14880420100c32,0x41808ac102c32,0x1404203c102c32,0x4189c08102c32,0x14042060102c32,0x4180810d432,0x1404680810e032]
set_option maxHeartbeats 0 in
lemma ZlR : Ze Zh ZeY := capStep Zq (Zn 362 423 0 (Zb Zj 48 (unW 0xfb1df14fdf2df33eb1df175f266df2df0e12db1dfcf2df4af33cfcb1dfcf2dfa1f2b11bb1dfbf2df4af31631efab1df41fa1f003dfd54df116375f362b61bf44af 9))) (by decide +kernel)
def ZeZ : List Zk := Zo Zg 256 8 [0x1404200810e032,0x1438040810e032,0x4686008102432,0x4206008102432,0x38046008102432,0x14045c083c1032,0x419e8081032,0x7004189c081032,0x4689c081032,0x4209c081032,0x38049c081032,0x418081074e6,0x280418081024e6,0x420081024e6,0x3804081024e6]
set_option maxHeartbeats 0 in
lemma ZlS : Ze Zh ZeZ := capStep Zq (Zn 362 423 0 (Zb Zj 111 (unW 0xdc1df8b110001ff8b8cfb11df52f0e8b303df23f8bcc1dfa110001ffa8cfaa8cf8bf203dfaabc1dfe00001ff8cf7bfdf6409dff6ff6f6409dfb8fb8f01fb8fdb103dfb8f223cf3cf7c1dff70df82bf70dfff2df2b23f53cf3cf6c1df8d70dfc70df4bcf2df33cf3cf5c1df2b8df2dfd68dfd54df33cf2b564dfd68df540001ff212b81f00df18c1df003df377edf4c1dff00001ff4cfff2df53c1dff00001ffef2df32c1dff00001ffdf2df31c1df14fff2df550c1df14fef2df33 24))) (by decide +kernel)
def Zfa : List Zk := Zo Zg 256 8 [0x14045c08102c6e,0x14042008102c6e,0x14380408102c6e,0x14280418102c6e,0x140420102c6e,0x14041808104c6e,0x2804180810246e,0x4200810246e,0x38040810246e,0x4209008106e,0x38049008106e,0x1488041808106e,0x4200810240c56,0x50040810240c56,0x4189008100c56]
set_option maxHeartbeats 0 in
lemma ZlT : Ze Zh Zfa := capStep Zq (Zn 362 423 0 (Zb Zj 78 (unW 0x2bf2b210001ffad1dfb92df9d1dfa92df92b68b58b82b5523f030001ffa388cd1f1a7df336d1df5792df8b0f0df1f0df52f58b23f55d1df3692dfa0f0df1a7df38ca34d1df592df0f0df7bfdf62b638cad0df3a4af36ad0df7bfdf6ad0dfa1f2bec5635f34e0001ff3a1f3 14))) (by decide +kernel)
def Zfb : List Zk := Zo Zg 256 8 [0x14c041808100c56,0x1404180810e056,0x14041808116856,0x4186008102456,0xfc041808102456,0x4189c081056,0x16c0418081056,0x280418081025a6,0x14500408100d0e,0x14041808104d0e,0x2804180810250e,0x14042008110e,0x14500408110e,0x1404200811a80e,0x558f00810740e]
set_option maxHeartbeats 0 in
lemma ZlU : Ze Zh Zfb := capStep Zq (Zn 362 423 0 (Zb Zj 65 (unW 0x2631ef5231ef8bf103dfff0001ff1bd00001ff47c4be0df87c4be0df438c431e1dff92df7c20f3f0001ff4e00001fffd1df610001ff7c20f63cf3cf9131ef44703df43cf3cfed1df2b87bf00df11c531efc531ef4cf703dfdd1df710001ff7be531efe531ef703dfcd1dff60001ff603df2a7df1faf4 15))) (by decide +kernel)
def Zfc : List Zk := Zo Zg 256 8 [0x420f00810740e,0x3804f00810740e,0x45c4408242c0e,0x4204408242c0e,0x38044408242c0e,0x14042040102c0e,0x42008ac102c0e,0x420088c102c0e,0x140420d0102c0e,0x4209c08102c0e,0x4209008102c0e,0xbc042008102c0e,0x14046808782c0e,0x14045c08782c0e,0x14042008782c0e]
set_option maxHeartbeats 0 in
lemma ZlV : Ze Zh Zfc := capStep Zq (Zn 362 423 0 (Zb Zj 59 (unW 0x4431ef35f4af3631ef4afa1f4cf77edf4431ef4afa1f4cf300001ff2f0001ff35f3010001ff635f32231ef8f1df35fcf2df37d5a9df432231ef635f32231effe1df35fbf2df3ee1df4af3d4f35fa1f52f5f131ef3d4f35f3d231eff6f8bfb8f6e331ef7131ef203df 14))) (by decide +kernel)
def Zfd : List Zk := Zo Zg 256 8 [0x14380408782c0e,0x2804180810d40e,0x4200810d40e,0x38040810d40e,0x1404200811ac0e,0x420081024f40e,0x5004081024f40e,0x418f00810f40e,0x1e404180810f40e,0x4200810244c0e,0x50040810244c0e,0x4184408244c0e,0x108041808244c0e,0x14041808784c0e,0x1404180a244c0e]
set_option maxHeartbeats 0 in
lemma ZlW : Ze Zh Zfd := capStep Zq (Zn 362 423 0 (Zb Zj 66 (unW 0x3431efae7df6431ef87edfd4fa1f3afd4fa1f071df702dfca2df9b602df320001ff9d231eff6f20fdbd231eff6fb8f403dff61df502dfaa2df9b402df9a2df965b202df072f0daf052f0023fff2df00102df372fadaf8cdafef2df0e3002df170001ffdaf20f603df6431ef4afa1f87edf4cf 15))) (by decide +kernel)
def Zfe : List Zk := Zo Zg 256 8 [0x2804180811640e,0x1450040811680e,0x60408e810240e,0x42008e810240e,0x380408e810240e,0x280418e810240e,0x420e810240e,0x51c084010240e,0x420084010240e,0x3804084010240e,0x2804184010240e,0x4204010240e,0x4180a0810240e,0x41808d810240e,0x58808d010240e]
set_option maxHeartbeats 0 in
lemma ZlX : Ze Zh Zfe := capStep Zq (Zn 362 423 0 (Zb Zj 92 (unW 0x22df1c2df812df9b2df9712df8b2df934f612df37b2dfa040df38c33a512df6b2df040df20f412df5b2df040df90a1f54cf0312df4b2df35f0e3212df3b2df3a1f34cf3112df32b2dfa111df38c3334fa3012df1b2df111df20f34ff02df0b2df111df9054cf034fe02dffa2df0e334fd02dfea2df334cf334f171dfb02df760001ff903df1ba02df860001ff4b20f703df 19))) (by decide +kernel)
def Zff : List Zk := Zo Zg 256 8 [0x42008d010240e,0x420097410240e,0x42008b810240e,0x20c04180810240e,0x13804180810240e,0x7004680810240e,0x7004200810240e,0x15404200810240e,0x8804200810240e,0x18c70040810240e,0x50fc040810240e,0x7004180878240e,0x2804180878240e,0x4680878240e,0x4200878240e]
set_option maxHeartbeats 0 in
lemma ZlY : Ze Zh Zff := capStep Zq (Zn 362 423 0 (Zb Zj 59 (unW 0x691df34e2dfa61f38ca33a591df33e2dfa61f0e3a491df2e2df61f7bfdf391df1e2df61f271dfb32df350001ff903dff431ef932dfad2df432df5d2df9332dfb9f9232df3d2df9f22df0d2df9a22dfbc2df9922dfac2df9322df4c2df222df3c2df8bfa122df2c2df 14))) (by decide +kernel)
def Zfg : List Zk := Zo Zg 256 8 [0x38040878240e,0x420088db0100e,0x1428051c40100e,0x1538042040100e,0x1428042040100e,0x1450280440100e,0x45c08ac100e,0x70041808cc100e,0x28041808cc100e,0x46808cc100e,0x42008cc100e,0x380408cc100e,0x14065408d8100e,0x14042008d8100e,0x14500408d8100e]
set_option maxHeartbeats 0 in
lemma ZlZ : Ze Zh Zfg := capStep Zq (Zn 362 423 0 (Zb Zj 84 (unW 0x471df620f1b92f952df5b3281df852dfe91df0752df042f1e023fd91dfa652df342f8cfbc91dfa552df342f390ed54dfb91df452df42f20fa91df642f4231ef4231ef252df0038c87edf023fd56df003df00371df620f692f19f4b92f19f3d92f19f2231ef442dfa74df3791df55e2df8b61f160df52f58b61f558b 16))) (by decide +kernel)
def Zfh : List Zk := Zo Zg 256 8 [0x2804180a58100e,0x280420088c100e,0x502804088c100e,0x1404200a74100e,0xbc0420099c100e,0xbc042008b8100e,0x145819c808100d,0x142858188008100d,0x145804208008100d,0x1438588008100d,0xc404190008100d,0x421e808100e,0x3805e808100e,0x7004189008100e,0x1540418f008100e]
set_option maxHeartbeats 0 in
lemma Zma : Ze Zh Zfh := capStep Zq (Zn 362 423 0 (Zb Zj 78 (unW 0xd231efb8fb8f503df41f2b60e080e023f2b0e81dfa388ca54df388334b0921df0b0e07b3df06bf7bcb1e0351df1b00351df4e07bfdb351df1b351df1b1d01d0a03df00331ef0263df640f8bf5c01ef5801ef571df2231ef620f2231ef162df50f19f091dfc52df7c20f 14))) (by decide +kernel)
def Zfi : List Zk := Zo Zg 256 8 [0x14c042008100e,0x516c0408100e,0x514c0408100e,0x1488041808780e,0x145804188008640d,0x42008c0102476,0x420083c10242e,0x41808ac40102e,0x1404203c40102e,0x420083cac102e,0x14045c44083c2e,0x14042044083c2e,0x14380444083c2e,0x28041808c01026,0x55808c01026]
set_option maxHeartbeats 0 in
lemma Zmb : Ze Zh Zfi := capStep Zq (Zn 362 423 0 (Zb Zj 70 (unW 0xebf0ff0001ff0038c0ebfff0001ff611df20f35fa1f77edf35f6231ef962dff03df35f862dff03df4af4631ef762df7bd54dfa1f1013df662df7e2df35f562df850001ff8bfe03df10f87edf00f43d13f7c4d6f849d6f4671df42231ef2231ef342df4da0df84903dfda0df4990df77fa38c4fb 15))) (by decide +kernel)
def Zfj : List Zk := Zo Zg 256 8 [0x42008c01026,0x380408c01026,0x280418083c1026,0x45c083c1026,0x420083c1026,0x3804083c1026,0x14045c083c4012,0x45c083cac12,0x1428045c083c12,0x14880420083c12,0x14280420083c12,0x14502804083c12,0x1488041844083e]
set_option maxHeartbeats 0 in
lemma Zmc : Ze Zh Zfj := capStep Zq (Zn 362 423 0 (Zb Zj 90 (unW 0x77edfa1fa1f871df620f62c19f4b2cdb2c20f7231ef7231ef372df00323fd56df013df8c77edf077edf0272df3013df4cf3a1f77edfebf0ff0001ff0bc0df023f0e0500ebf3ff0001ffabc0df338c3ebf0ff0001ff00338c0ebfff0001ffbc0df20febf0ff0001ff0611df023f052f034f00ebf3ae2dfa611df38c3 16))) (by decide +kernel)
set_option maxRecDepth 16384 in
def Zuj : List Zk := (((((Zhy ++ (Zhz ++ ZhA)) ++ (ZhB ++ (ZhC ++ ZhD))) ++ ((ZhE ++ (ZhF ++ ZhG)) ++ ((ZhH ++ Zes) ++ (Zet ++ Zeu)))) ++ (((Zev ++ (Zew ++ Zex)) ++ ((Zey ++ Zez) ++ (ZeA ++ ZeB))) ++ ((ZeC ++ (ZeD ++ ZeE)) ++ ((ZeF ++ ZeG) ++ (ZeH ++ ZeI))))) ++ ((((ZeJ ++ (ZeK ++ ZeL)) ++ (ZeM ++ (ZeN ++ ZeO))) ++ ((ZeP ++ (ZeQ ++ ZeR)) ++ ((ZeS ++ ZeT) ++ (ZeU ++ ZeV)))) ++ (((ZeW ++ (ZeX ++ ZeY)) ++ ((ZeZ ++ Zfa) ++ (Zfb ++ Zfc))) ++ ((Zfd ++ (Zfe ++ Zff)) ++ ((Zfg ++ Zfh) ++ (Zfi ++ Zfj))))))
set_option maxRecDepth 16384 in
lemma Zy : Ze Zh Zuj := (Za (Za (Za (Za (Za Znx (Za Zny Znz)) (Za ZnA (Za ZnB ZnC))) (Za (Za ZnD (Za ZnE ZnF)) (Za (Za ZnG Zll) (Za Zlm Zln)))) (Za (Za (Za Zlo (Za Zlp Zlq)) (Za (Za Zlr Zls) (Za Zlt Zlu))) (Za (Za Zlv (Za Zlw Zlx)) (Za (Za Zly Zlz) (Za ZlA ZlB))))) (Za (Za (Za (Za ZlC (Za ZlD ZlE)) (Za ZlF (Za ZlG ZlH))) (Za (Za ZlI (Za ZlJ ZlK)) (Za (Za ZlL ZlM) (Za ZlN ZlO)))) (Za (Za (Za ZlP (Za ZlQ ZlR)) (Za (Za ZlS ZlT) (Za ZlU ZlV))) (Za (Za ZlW (Za ZlX ZlY)) (Za (Za ZlZ Zma) (Za Zmb Zmc))))))
def ZhI : List Zk := Zo Zg 256 9 [0x14280408100c99,0x1428041808100d61,0x14041808100d61,0x14041808100c30c9,0x14041808102c0cc9,0x4180810240cc9,0x14041808b8100cc9,0x140419c808100cc9,0xbc041808100cc9,0x14581808100cc9,0x14a8042008100cc9,0x14042008100cc9,0x4180810240e65,0x41808100cf9,0xbc041808100cf9]
set_option maxHeartbeats 0 in
lemma ZnH : Ze Zh ZhI := capStep Zy (Zn 362 808 0 (Zb Zj 543 (unW 0x200b02297f00b0b02200f00b06c4f97f1020e01010112010121211e02020e022e0bdbc4f97f10b197f1610b197f100f110b2c4f23d212120b0bbc00bbc05df11dff11df0202020083adf2b41ef2025c0220202e2022020020200200241b1b45c38f1b4bc4a801df4bc1b36a4e3ffa41ef1b1b438f363a41b438f3a7f33801dfa44b0e47b41b1b3444ba41b5c0e4bc46bc3e3ffa41ef1b430e4020400bc4200bc00f681df4d01df010e3f1b41ef104010100141e1010e04d64df040b41ef03e4df04020400b4bc0204bc064c01df0100e3ffa41ef104010104041e1010100404100400bc0e0bc3bbc0d3f0bc481df0e3ffa41ef03b0e010d64df3e0bc0bc4b0e0bc3bbc38f40e0e3ffa41ef1e012e03b0b0bbc00bbc06501df301df0e3ffa41ef1010100202020102e101010010110100100bcbc60e3ffa41ef0a2bdf86f11e0bc3bbc38f4001010e03b020dbcbc61e3ffa41ef12112043b38f43dd3f0e101e10442248fc4bc4824bcfc7b480e141142e14144e1410e43e14413ffc4b1e4c2f84646fc43d3e425f4c51df13f41b1b813fedca41ef1b1b25f01fc51dfdb46641b1b841f25fc51df5d46641b84941efa7fa0f81f30f25f430f430f430f830f30f430f30f4 57))) (by decide +kernel)
def ZhJ : List Zk := Zo Zg 256 9 [0xa8041808100cf9,0x14041808100c307d,0x14041808106c7d,0x14041808102c0c7d,0x140418102c0c7d,0x4180810240c7d,0x1404188008100c7d,0x4189008100c7d,0x1404204408100c7d,0x1438044408100c7d,0x166c041808100c7d,0x1428041808100c7d,0x14042008100c7d,0x14380408100c7d,0x14041880100c7d]
set_option maxHeartbeats 0 in
lemma ZnI : Ze Zh ZhJ := capStep Zy (Zn 362 808 0 (Zb Zj 436 (unW 0x2b07d2b00200bc008010e0101010101101101101011ab41ef1e12bb0ff0ffcfc2b201df201dfb0f0e2bfcfc5db8b2bb0f5fcfc2bdb5d5a5f2bc1fb0f5fc2bd7f55201dff0f0e2bcbfc2bcb2bcb573f52bd1f26f85cb0fb0f8b0f87f0df7f0df826f3dba326f8b0f8db5d3a326f8b0f8b60001ff337f0dfd1f803f0e8cb8cb373f388bf0dffcb0f0e82bc2fbf0df8861dbfcdb1070001ff8811e8222ccdf2b86bfc2b28fc803f6e103f1158f58f18b2b17f8b1e2bfcfc2b8b82b0e5c1f2be8f2b52e2b5c8817fa8826f88a338170001ff831e862b8222b8803f41f0e8220ffe12b828bcfcbc0e80805d0e80e102e103f1da41efda41ef14b3f0df09f7b5f0df6b3f0df09f4e14e206fe100204b74f063ddf01086f0048f10020e04b74f010101127f10110110106e17b20cb0db74fe8fdbf7e41ef116e41ef12217ffcb0f2b4b8117c41ef2e100e1222b862b8822845f6880ffe162fcf11219c41ef12264ffcb0f2b7d83e1da41efda41ef11497f00b4bc01400f04bc09bf4c01dfe3f4b41ef10401014104041e102020e02020e01 50))) (by decide +kernel)
def ZhK : List Zk := Zo Zg 256 9 [0x1404180a180c7d,0x14041808121c7d,0x4180810240dcd,0x4189008100ca5,0x4184408100ca5,0x41808100ca5,0x14041808100dd1,0x14041808100c30dd,0x14041808100cdd,0x140418082c0c1d11,0x41808240c1d11,0x1428041808100c1d11,0x14042008100c1d11,0x14380408100c1d11,0x41808100c35d5]
set_option maxHeartbeats 0 in
lemma ZnJ : Ze Zh ZhK := capStep Zy (Zn 362 808 0 (Zb Zj 455 (unW 0x4b521df931df7b931df5d1df521dff31df12121212122121215e219d0e284f984f2fb2193df0e211bb28b7c49fdb8b57c49fbcf5fc1df07c55050d41ef565f65f096ff0f5084f5b84f55cf49f53b7e2df59c555c7cdba3bcf7cec1dfa1e365f65f3f5f2d3364f1b84f5b84f36e2df3ab337c60d1df49f65f62f7b75f2df84f6c4bd21dfd31df7bd31df2d1dfd21df741df3e25e125e1656df65f119d0e184f984f0e13b2df0e1830df211662bcfdc1df03e1a57df65f053f21040f3b84fac84f1762df1413dfb52df11e26b68f68f22cb360dfdb68f68f1624e17c41ef112717171171176e171176600f217c41ef71727cb770f68f77170e1c8f2c8f862b8822897ddf810df6897ddf88e171717163c41ef71174e1771e174b31f33f7b33fa0f31fff0df133f1ff0df14b133f1ff0df1b3f113d231f200f2121262b81133f0e1ff0df1803f3d881e11cf941ef5e100f4e1222b8212821e1631f02033f022ff0df013f03d31f13f22df0df0e010102010101211201211e02020e024bc11dff8f7be11df4bc11dff8fae237fea41ef09fe22b862b8822803f68803fe1eb41efeb41ef0e158f0e1bb41ef1da41ef1e1222b862b8822803f0c0001ff880afe1ab41ef1e1 57))) (by decide +kernel)
def ZhL : List Zk := Zo Zg 256 9 [0x140418082c0c1ced,0x1404182c0c1ced,0x41808240c1ced,0x1428041808100c1ced,0x14042008100c1ced,0x14380408100c1ced,0x41808100c35d9,0x1428041808100c1e21,0x140418082c0cb01d,0x14041808100cb01d,0x41808240c941d,0x140418081030481d,0x140418082c0c481d,0x41808240c481d,0x1428041808100c481d]
set_option maxHeartbeats 0 in
lemma ZnK : Ze Zh ZhL := capStep Zy (Zn 362 808 0 (Zb Zj 361 (unW 0x94f00f0d2f74b174bdd07b03dddfb002020100e170f0e10100b011fb01159f0bb021e0101000e100db0e001f1010e03b10110014e00e621dc67117719c41ef1771714be01df07b04be01dfe01df0020260101213d26cf2b941ef1200b092fb02201f1e0101002120066003b0707075b3c770e001f03b05d010e03be0fac2e07c65e1df56f62f6f2df30f4b821df0bf7b0bf3e1df821df241df01fe2835dfd941ef2e270ff93df1e29922fb212bb210e28b07c56fdb8b57c56f85f5db9d1df01e5096ff0f505b5b55603df56f53b0e55c7cadba3251df7cdb8d1df1e3f5f2d333daf2df31b0e37c6db56fad1df62f6f2df30f4b031dfe31df7be31df0e1df031dfa41df4e2ee170f1c2df1e1991e122e100204b1e0df0020e04b1e0df010101e1012e01000e101100e10c0e17b20cb0db1e0df69e0df285f7d1df3e1053f2106b272df13be0fac1e1 41))) (by decide +kernel)
def ZhM : List Zk := Zo Zg 256 9 [0x14042008100c481d,0x14380408100c481d,0x1404180864481d,0x1404180811500c301d,0x14041808102c0c301d,0x140418082c0c301d,0x4180810240c301d,0x41808240c301d,0x1404188008100c301d,0x1458041808100c301d,0x1470041808100c301d,0x1428041808100c301d,0x14046808100c301d,0x14042008100c301d,0x14380408100c301d]
set_option maxHeartbeats 0 in
lemma ZnL : Ze Zh ZhM := capStep Zy (Zn 362 808 0 (Zb Zj 334 (unW 0xd22f0d7da90df5d22f0ddc0d160001ffa90df22faaf9c5f1dff0f05b5b22f22f0d3bc13df5db0a90df75fe1f055c22fd8f9941ef7dd8f6b24f22f6b6be50001ffd8faaf9941efab4f1df2dd8f060001ff1bb13df3ba0001ff750001ffd8fa7f450001ff28f322f460df7d960df7dec060001ff7222df77a7e50001ff7a13df377960df450001ff28f722f9941ef7d4b0d602df30f913df22fe02dfececbc41ef060001ff813df5dd02dfdc077f2df78f158f0bca0f72f53f1d90df16b80f54fcbbde9f80f54f2bd254f2f50001ff14c14c3b0001ff11de1df22c2dfcb0b4c99b7f80ffb4c22b50001ff4c6180f1e8f12450001ff117c0001ffe8f11640f1bd154f19d113f1df1120a2df099f90001fffb0e1560001ff04c2011017b6bcdf7b6b580df653fdc560001ff53f6eba20001ff1201f0001ff3be0fac820001ff0ceb2c0001ffeb053f112f01617f122f59f1e0f1017830001ff19c0001ff165f00204b69f0207b04b69fe4f110100e161027071711712e0101710094f0db0e0d2f0e0b3f3d05005b003b52e05c94f4ba3330df94f4b94fb3f43f332da31b5b94f3be1df0e3 53))) (by decide +kernel)
def ZhN : List Zk := Zo Zg 256 9 [0x14041808780c301d,0x1404180810b4301d,0x140418600810301d,0x1404188008100d301d,0x14041808100d301d,0x14041808106c1d,0x1458041808100d341d,0x14041808100d341d,0x1428041808100c541d,0x14041808100c541d,0x1404180811140c1d,0x1404180811500c1d,0x140418082cb40c1d,0x4180824b40c1d,0x142804180810b40c1d]
set_option maxHeartbeats 0 in
lemma ZnM : Ze Zh ZhN := capStep Zy (Zn 362 808 0 (Zb Zj 336 (unW 0xf41df6b0e51df09d88ffcf6c58f65f4be21df07b073fe21df841df002020100b010ddfb0e10b7f1bb020100e1e40001ff0e11e01010656df65f110e1f3e03b00c0c0067a0001ff0e0150001ff10100a57df65f004b64e03b5b3c01710708e41ef0fc41efec41ef65f604b621d51df6f32df0bb00f2df3b5b5ba0f3c179c41ef11710010d4b6651df4bdcb3f7a941ef7677bb70d75b5b771b71177651df6074b6b632df0da941ef30ff13df49f4b621bcf032df7a941ef7177bb71784f5b84f78e2df71177165f65f058f58f074b6bbcfa941ef84f158f58f1e24b44fdbf227b45f4b44fdbf1620e145f1e14b1171717171177e17664b21ec522df7177bb7fe2df784f5b84f71711771007bc66084f16bcb216b62107f61100f5d3e164b621c90dfcb21176b1e158f166512df21dceb717727cb7a13df68f770e17 40))) (by decide +kernel)
def ZhO : List Zk := Zo Zg 256 9 [0x1404200810b40c1d,0x1438040810b40c1d,0x418081024740c1d,0x4180824740c1d,0x4180810242c0c1d,0x41808242c0c1d,0x1428041808102c0c1d,0x14045c08102c0c1d,0x14042008102c0c1d,0x14380408102c0c1d,0x140418083c2c0c1d,0x14041808642c0c1d,0x14041880082c0c1d,0x14041860082c0c1d,0x14041844082c0c1d]
set_option maxHeartbeats 0 in
lemma ZnN : Ze Zh ZhO := capStep Zy (Zn 362 808 0 (Zb Zj 425 (unW 0x6b1d7f0113b10c20cb064f74f6dbf2fc3c0001ff1f30001ff6e1016b1cb0113b10c6207fcc0001ff630001ff1e100e11e0bc3bbc00c3c0001ff1e0522dfe33df010e064b15d0113b10c1a52df22823df10fc0f11f4be4f01e171e1064b14b0113b10c1a52df227b51f613df2c0c0001ffb2f10101b2f11b0001ff310001ff00e1011010e0f00650001ff00ac00cc3b064f9d0e05b5b0e01b3b0362df0d33df052e05ce0ff1f6b76f950001ff72f91fac0c64ff62df32d76fcf2df1bf10001ffce0001ff6f1dfe1f133df3410001ff76f3d90df5c00c0650001ff1e0ac064f9d2e0162df0b33df031e0e0fed650001ff10cc082df1b30fa33df6ba2f0cb0410001ffa2fe5f0020220de0001ff00b0997d0001ffa2ffb0bb083f0101e5f1002df1070f033df11510001ff1e0101153f0fd0df001060010111e0991e0101011e06bb1f0cb0010001ffb1fd5f0025c037f6941ef221f0001ff00b0993d0001ffb1ffb0202d5f243f2ee1df070ff23df12810001ff1e0202253f0fd0df00204b002022005c37f6941ef0e099002001012e0f41df0db0e0e51df2e05b5df41df003b0b7f0f40001ff9c0507941ef7941ef065f65f05cf41df4ba3151dff41df6b2da31b5b3df41df33b7f3f41dfb12dfab0e358fbb41ef65f65f3 59))) (by decide +kernel)
def ZhP : List Zk := Zo Zg 256 9 [0x14580418082c0c1d,0x15040418082c0c1d,0x14880418082c0c1d,0x14a80418082c0c1d,0x14280418082c0c1d,0x14045c082c0c1d,0x140420082c0c1d,0x143804082c0c1d,0x140418442c0c1d,0x14041808e00c1d,0x14041809dc0c1d,0x1428041808104c0c1d,0x14041808104c0c1d,0x14280418084c0c1d,0x140418084c0c1d]
set_option maxHeartbeats 0 in
lemma ZnO : Ze Zh ZhP := capStep Zy (Zn 362 808 0 (Zb Zj 502 (unW 0x3b8d0cc8d3b1af0cc3b4b8da51df0831df003b3b5d8d0cc0c01af0cc3b8da51df292df802df1092df0831df0e03b0a51df017f000d1df1af0cc64b8da51dfccc2fcc4b831df1b3bcc6bcced0001ff1d0001ff6c831df05e1dfa0f04b0a7f0e03b8d04b1e03b5b5b03c1b04b017004bb3f73fcc1b30f0020d2fd2f020d2f0abfab0df9b0df02003b0101840001ff010103e1012e010100100204b7cf0207b04b7cf3a0df05e0001ff21003b01010c010100e1c10001ff1eb0e1012e0101001100204b74f01101011020e016f74f010104e1012e00e1001ac00cc3bfc0df0e0face0fcccc3b06e0df0e0face0f001b3bcc3bfc0df0ace0fcc3b7e0001ff502df9d733df9c060001ff06e0df0e0e0ff72df03b0db40f00fc1dff1f91fac5ce0fe0face0ff1f76f4b91ff1f76f76f61b91ff1f76ffaf91face0f4e0001ff6b402df9d633dfab5f0001ff9e1df76ff1f76f43f91face0f862dfdb8d1dfd90001ffdf0001ffec1df00ac5c0e0fac06c0df0600cac0c02d0df001d0df06c0df09d0ace0f7e0001ff302df9df90001ff613dfd52df02d0df2e00c0db40f00dc1df20cce0f6ac0cccc2f3021efed3b41efcc3d3e9df5e0df1b3bcc3c0001ff1aaf602df9d433df6c5e0df01672dfad1df0b3f0e0100bc10bc60bc3bbc01010103b2e0e0f0ac00c2fcc00b72df0cc3b0010ba0001ff0513df003b001010ccc13bfba0001ff21850001ff103bb3feebdf1e1011002ccdf00c46f03e0df060fcf01f9c0001ff000e3b03b00032dff33df0106d41ef0e0 71))) (by decide +kernel)
def ZhQ : List Zk := Zo Zg 256 9 [0x418800810240c1d,0x5804180810240c1d,0x2804180810240c1d,0x4200810240c1d,0x38040810240c1d,0x4180918240c1d,0x4180864240c1d,0x4188008240c1d,0x4186008240c1d,0x418f008240c1d,0x4184408240c1d,0x58041808240c1d,0x104041808240c1d,0x17c041808240c1d,0xa8041808240c1d]
set_option maxHeartbeats 0 in
lemma ZnP : Ze Zh ZhQ := capStep Zy (Zn 362 808 0 (Zb Zj 525 (unW 0x11fb00b0bbc011360001ff00bbc05cf501df301df02020200e10102e101010e010100192fb00b0bbc022360001ff00bbc05cff11dff11df83adf3d41ef2020201220202e20bb01020e020200211fb10e0b11360001ff10b0b41fcb0df9b0df11213e21eebdf01fe190fbc41df70f0ba4f0b079f07becf7b0b0cc2dfa4fc41dfbb00b02002020107b9bf101c41df1d02df101001010014b3f0df09f110b0e1fb17b5f0dfeb2df3f0df09f4e23e1c22df01fe14bc11dff8f220b292fb27be11dfbb2dfc11dff8f1e237f6941ef3e212a22df8e2bb214e24b7a0dff7f110b0e1fb17b9a0df4b0001ff7a0dff7f1e2114e0001ff121221e1022df00fe1d7f590df016f0bc0bbc090fbb41df7b05b2df590dfb41df0020bb083f0220101b41df10646f1c02df11e00e10014b140dff30df7b340df3d140dff30df110b0e1fb0e101f13e25e12be14b211df011df7b411df6b211df011df110b0e1fb0e1760001ff10e2976df0e24e16cf2b941ef4e1bb5e10e90b0b00e900b00e0b06e0001ff5ec0001ff09000b08b099505b02dfda2df59f1df050094b0e0596f0050e9450001ff9b43f39b9b1e96e0001ff36b3da9b95c9a6c0001ff39b993a02dfca2df38f1df33a6b39941f3f5fa33969fb0bc2f0bb50001ff1cb0001ff17b050001ff01e0b6d55f7e0001fff90001ff200b1c00001ffba2df7f1df0100f62f0fb7d0a4f001f7b6b0b0010e01012e0111e058f00bc0bc0fbf92df001083f00113e0111e0 68))) (by decide +kernel)
def ZhR : List Zk := Zo Zg 256 9 [0x28041808240c1d,0x42008240c1d,0x380408240c1d,0x1404180840100c1d,0x418088c100c1d,0x142804180864100c1d,0x1404200864100c1d,0x1438040864100c1d,0x145804180884100c1d,0x1404180884100c1d,0x14041808d0100c1d,0x14041808b8100c1d,0x1404195c08100c1d,0x142804188008100c1d,0x1404208008100c1d]
set_option maxHeartbeats 0 in
lemma ZnQ : Ze Zh ZhR := capStep Zy (Zn 362 808 0 (Zb Zj 437 (unW 0x5cd90df2d711df9c0001ffbc1bbc5b0c15f711df28f03fd90df0c81f0c30c0001ff3f9f412df623df711dff64dfd90df3d90df011bed4b2df003fcce64dfe8fbb017f3b84f5b84f3c3b0001ffcc0001ff2103f10c81f01ebf171101103b41ef3b0001ff0e03b5b5b03ce40001ff003b0e00c001710e03b0d6bb00d3b5b5b3b0001ff3cac0001ff21dc12f1f42dfec01711012ccdfdb56f1cf0cb6bbbbb961df011cb3b5b5b1b0001ff3c77f961df9b0001ffbc85f6462df013b85f3b97ddf174c0001ff961dfbc01b56f018af2178f450001ff85f03b0010fc0f10f55d055bc0f51b3b55b7f5ac0001ff8b55c0f510f10f556e0001ff0c0f5df1df01e505cc0f2d6ba331b5bc0f36bb7f33ac0001ffa33350df3c0f36e0001ffa3cf1df2e3c0f614b1bba0001ff46f1192df10fbf1df4b50f07b0af0001ff50fe7f00202010c3f011e7f011b00001ff010bb2bb0102e100e11e0101bb0e017b6bcdf7b6bcd360001ffbb05cf3b5b5bca0001ff3c1dc0001ff211d0f1e4f0e181f0e10c0e0001ff021e171af1df1e10710e90e0b990e0b8e0001ffb10001ff990b0b9b2df212dfaa2df1f1df992bf0b0b6b2df310001ff96fbf0001ff3d1df0e94b9b64f9b95c98e0001ff600001ff16f9b998b2df112df9a2df0f1df12f9b995b2df310001fff5fbf0001ff2d1df9696dfb55f0b0bc2f0e0b70f6d55f25af7b150001ff0e0b6d55f9e0001ffb00001ff16c2df7bebf0b0b6d55f7b2dff02df8a2dffe1dfdb5c2df16e1df12f0b0b6d55f4b2df310001ff62fbf0001ff7e0001ff 72))) (by decide +kernel)
def Zfk : List Zk := Zo Zg 256 9 [0x1438048008100c1d,0x4189c08100c1d,0x142804186008100c1d,0x1404206008100c1d,0x1438046008100c1d,0x4189008100c1d,0x142804184408100c1d,0x1404204408100c1d,0x1438044408100c1d,0x1520041808100c1d,0x14a0041808100c1d,0x1470041808100c1d,0x1488041808100c1d,0xbc041808100c1d,0x153c28041808100c1d]
set_option maxHeartbeats 0 in
lemma Zmd : Ze Zh Zfk := capStep Zy (Zn 362 808 0 (Zb Zj 422 (unW 0x7af840001ffcc003f00200b0b0200b0df2dfc4f97f0bb2bb000b0101472df010103e10bb2e0101010e05b05b3c0c2f1b008b0001ffc10001ff0e0cc00cc3b0017bbf003b0bb00d5b7d5b3c0d9721ef1b10d9b0001ff2a0001ff270df05f116fec00ddc0d372df17bc41ef6c270df012afbb0225b41f5b3c77f56f7c56f1b56f00f56f9b0001fffc0001ff2113b85f3b156f85f1272df171e100e1bb030ddf84f84f5b3c43f49f7c05f760001ff00f9b0001fffc0001ff2113bbcf3b1bcf300001ff171101165f8b5aaf055bb0f51b3b50b0ffccb0001ff8b5b0ffcfc564f0cf05f22df3e505cb0f2daafa331b5b0cacb0001ffa326fb0f64f0cf33e22df3e3b0faaf11b1bdcf64ffc3d0001ffd22df4b31f0e0207b0de2df31fff0df20033f0100bb2bb01ebf0100e101e11e01bb0e0101a6f58af055bf3f51b3b5f3fa6f8afa5f5f3fa6f07f5579f508c0001ff422df9c1e50555cf3f2d8afa331b5b0c8afa3ba0dff3f379f338c0001fff3f322df9941efab3e3f3f8af11b1bed9bf9da6f8c0001ffd32df6c4b66f0e0207b06e0001ff66f2b0df20018f010079f21018c0001ff0100e101122df1eb0e11e0110e010110e05bd90df01b3b0d90df06b2df0e0361df000c2e0922df723df0074df0e0 58))) (by decide +kernel)
def Zfl : List Zk := Zo Zg 256 9 [0x14fc28041808100c1d,0x150828041808100c1d,0x153c041808100c1d,0x14a01808100c1d,0x1428581808100c1d,0x1458042008100c1d,0x1504042008100c1d,0x14a8042008100c1d,0x1428042008100c1d,0x1450280408100c1d,0x14385808100c1d,0x14041808400c1d,0x14041808780c1d,0x418088c0c1d,0x1404188008640c1d]
set_option maxHeartbeats 0 in
lemma Zme : Ze Zh Zfl := capStep Zy (Zn 362 808 0 (Zb Zj 411 (unW 0xcb226bbc10fbc11fe4f5d73f010670f1a03df0101711a74dfdc41ef04b50fe7f7bc3f46f50fe7f2c3f2e7f2860001ff1eb1eb1eb126150f1db120e11e26b68f68f22cb360dfdb68f68f17d20e13b1e1eb112717171170e176e171172540df2e4f7bcde4f6bcdf2540dfdb41fd0f6bcd6bcde4f2540df540dfcb3bd0f6bcde4f1540df21eb1ebeb10eeb11eb540df2161cd181f11b7f1eb118b00461df000c78f8b078fccf78f06faf0b5f461dfbbf0578f00e1b05bc0001ff050578f02cf5312dfe23df50461df0e078f5074df057941ef0530f25fc51df1b1bb5fc51dfa0f30f7c673f43f0e1be72df30f403dfb32dfdcfc51df30f41f7c8b0001ff2de41df1b5c5b1b5b0e1bbe5df4d41ef1bb5fe41df70f36e1f43f0e1b30f3c0001ff3a32df9941ef9afe41dfcb36b2d05fa31b5c5b38f1bbc315fbc3d0001ffa30e1b38f810001ff1e31b32da5c5b6b0df1b312f4c0001ffa33faf331b6b0dfa72df1e32d451df2ccdf5c5b78f78f1bccf5cf060001ff4b0001ffdcf451df29f0e1b31b78f6c0001ff3332dfb23df451df1bf64df58f2ccdf061df1fcf178fdcfccfc2fe50001ff5b0001ffdcf061dfe1f1cbf0e1b672dfa23df061df1e64df58f1e243f7c761df221bfe50001ff5b0001ff7c761df15d0001ff20e156f1e1572df05fe1005b3c05b0001ff020001ff00cc2e076b0001ff0ba0001ff7c3b0001ff7d0001fffce32dffcf7af29f70f492dfa6fa941ef 67))) (by decide +kernel)
def Zfm : List Zk := Zo Zg 256 9 [0x1458041808640c1d,0x1428041808640c1d,0x14042008640c1d,0x14380408640c1d,0x140418083c102c1d,0x140418083c2c1d,0x140418083c101d,0x140418083c1d,0x41808100c9435,0x41808100c4835,0x4180810240c3035,0x41808100c3035,0x4180811400c35,0x418081024740c35,0x4180810740c35]
set_option maxHeartbeats 0 in
lemma Zmf : Ze Zh Zfm := capStep Zy (Zn 362 808 0 (Zb Zj 608 (unW 0x6bb1f0cb0f40001ffb1fd5f00202208af00b099f90001ffb1ffb0202d5f2c10001ff204bde0001ff12850001ff1e0202253f0fd0df002060e020220e09900202011e04b621df07b06b621df041df001010100b010ddfb0e10e1f110100e14b0e11e02020216b80f54fcbbd70f80f54f1bd154f1e8f14c14c64f11b20001ff19c0001ffcb0b4c99820001ff80ffb4c5d0001ff115f1070001ff4c6280f2b3f2259f1246f41f2266b2bd254f270f221940001ff22ca0001ff0999dfb21200e275f04c22024bdd07b04bddfb001010100e13d121f19d41ef1100b011fb01100f1e0fb02002110bb04be01df07b04be01dfe01df001010101214b2210200b092fb02261e0202002210251f2b2f6b2cb2f27c0dfcb51fdb2cb2f1eb21eb1eb1eb7c0df21612c160e100206b2c020cb06b2cb2f110102e104b2101051f011b2f011b2f00e1012e01010100206b2c020cb06b2cb2f160101b2f14bf207c0df0cb051f09d2c75f2cb2f07c0df2e01011019d0060014f1e01011012e012f2c2e011fc0f0e10f8b950dfc0f11fc0f0e10f5f9f950df9c9c5c0f9c51b3b9c9c5260001ff9c5950df9c5c0f9c59c9c59c950df8b511f57d10f541f559c55a250dfa5cc0fc0f11fc0fa250df70f350df343f250dfaba31bab3c0fab36becfabab3250dfa3ab3abab3ab250dfa33d311f3a7f33ab332650df10fc0f611fe4f10fc2f10f40fdb650df6c1673f6c1b3b6cdbecf6c650df176c650df7b100f6c222ccdf11fe4f3d10fccfdb41f7b40f15f0149f49f13bb03df017116d41efa74df0 72))) (by decide +kernel)
def Zfn : List Zk := Zo Zg 256 9 [0x4180810242c0c35,0x41808102c0c35,0x419000810240c35,0xc404180810240c35,0x2804180810240c35,0x4200810240c35,0x38040810240c35,0x4180918100c35,0x4180864100c35,0x4190008100c35,0x4186008100c35,0x418f008100c35,0x4184408100c35,0xc4041808100c35,0x104041808100c35]
set_option maxHeartbeats 0 in
lemma Zmg : Ze Zh Zfn := capStep Zy (Zn 362 808 0 (Zb Zj 538 (unW 0x11fb10e0b11360001ff10b0b41fcb0df9b0df8e1eebdf5e1213e20e190fb541df70f0ba3f0b079f07becf7b0b07c0001ffa3f541df0e731df02002020107b17f202541df2653df202002174df020024b3f0df09f110b0e1fb17b5f0dfabf3f0df09f132f0e11cf941ef5e1840001ff5e12e210e20e14bc11dff8f220b292fb27be11df8b0001ffc11dff8f1e212bb5e212a40001ff01fe24b7a0dff7f110b0e1fb17b9a0df8b0001ff7a0dff7fbe1a40001ff1e11e21121221121d7f390df016f0bc0bbc090fb341df7b02bf390df341df002083f12f83f0220202341df10640f24cf20174df0e02835dfd941ef220024b140dff30df7b340df3d140dff30df110b0e1fb0e101f11e2f1e2f9e121f19d41ef14e2121e14b211df011df7b411df6b211df011df110b0e1fb0e1a60001ff6e1bb8e14e2121e10e90b0b0932f000b08b00e900b00e0b029f8bd90001ff0990b0a5fc40001ff8b07af8b740001ff0094b0e08b96f008b0e9faf9ba9b99a640001ff64fa9b9b1e929fa6b46fa9b99ac40001ffaa7afa940001ffa6ba9941faf5f0ea969fb0bc2f0bc50001ff100b2b5f27b160001ff01e0b6d55fdcf70f1f50001ff7af940001ff0200f62f0fb7d0a3f001f7b6b731df0e00b0020e020200223e0bc0bc0fb7d83f2e02083f00220e02200d941efd941ef006ba2f0cb0350001ffa2fe5f00101cf941ef119af00b0993a0001ffa2ffb0101e5f1c10001ff104bde0001ff11450001ff1e0202253f0fd0df0bb0020273df1cf941ef0e020221e09900bb0083f00102012e0 72))) (by decide +kernel)
def Zfo : List Zk := Zo Zg 256 9 [0x17c041808100c35,0xa8041808100c35,0x28041808100c35,0x42008100c35,0x380408100c35,0x14041808100d49,0x4180810240d72,0x14042008102c0cb2,0x14041844082c0cb2,0x4180810240cb2,0x1428041808100cb2,0x14045c08100cb2,0x14042008100cb2,0x14380408100cb2,0x140418083c10b2]
set_option maxHeartbeats 0 in
lemma Zmh : Ze Zh Zfo := capStep Zy (Zn 362 808 0 (Zb Zj 320 (unW 0xce1df00b6f00c6f1e02c2c0e03bac3b032f3bc1f005b5b003b3bbe1df5cacdb3df2d2d41b05c03c2e0aced4ae1df0900001ff00db3df009fb1e093fc6f2b9e1df93fb6f8e1df0900001ff004b00991e0204b7cf0207b04b7cf3a0df010e010f941ef1010100e146f121f19d41ef1012e01011e41ef00110e90e0b932f90e0b7a0001fff50001ff990b0bcb0001ff050001ff5afe10001ff992bf0b0b493df4e1df96fc63df6d1df0e969b43f9b997a0001ffa40001ff16f9b99cb0001ff050001ff5af320001ff12f9b99393df3e1dff5fb63df5d1df9696dfb55f0b0bc2f0e0ba0f6d55f1ca0001ff7b060001ff0e0b6d55fb7ff40001ff17af7b250001ff0b0b6d55f5aff40001ff5af520001ffdb3a3df27e1df12f0b0b6d55f293df2e1df62fa63df4d1df11fb00b0bbc011360001ff00bbc05cf501df301dfe3f4b41ef1010100e10102e102020e020200192fb00b0bbc022360001ff00bbc0ca3dff11dff11df10bb002020201220202e202020e0202002 47))) (by decide +kernel)
def Zfp : List Zk := Zo Zg 256 9 [0x1428041808100df2,0x4180810243096,0x4180810740c96,0x2804180810240c96,0x4200810240c96,0x38040810240c96,0x14041808102c304a,0x418081024304a,0x142804180810304a,0x1404200810304a,0x1438040810304a,0x1428041810304a,0x142804180810544a,0x14042008102c0c4a,0x2804180810240c4a]
set_option maxHeartbeats 0 in
lemma Zmi : Ze Zh Zfp := capStep Zy (Zn 362 808 0 (Zb Zj 189 (unW 0x7f1df400001ffc7fed4c8c3df21f106f1df93f72f21f0e33c6eddc329df44dc4bdc98f8c3dfdc0e82f182f5f1dfdc60fdcdc7c3df32fdc60fc1fc6f563f63f60f2b5f0f63f54f1df5c60f820df6b600fc6f3fdfd83d1ffd360f98f9c3dfc6f83f1df1400001ff27b4b6c3df32f4c0e121120e12f1df5c3df1c60f2e11f1df0800001ff036f032f0048df0e0c1f2c3df06cf0590e0a5f00f1dfa500001ffa36fa36f6b36f3da6cfa3a9b936facb3dffe1df500001ff36fed04c3c3df6cf20ee1df00db00048df048df00c3df06cf015c37f20100de1df2500001ff27b4b62048df64c2126cf4e2fb3dfed4 30))) (by decide +kernel)
def Zfq : List Zk := Zo Zg 256 9 [0x4200810240c4a,0x38040810240c4a,0x1428042008100c4a,0x1450280408100c4a,0x1404180840104a,0x142804180864104a,0x1404200864104a,0x1438040864104a,0x418081024740c32,0x4180810242c0c32,0x14046808102c0c32,0x14045c08102c0c32,0x14042008102c0c32,0x14380408102c0c32,0x14280418102c0c32]
set_option maxHeartbeats 0 in
lemma Zmj : Ze Zh Zfq := capStep Zy (Zn 362 808 0 (Zb Zj 193 (unW 0x6680df98f780df5021ef6c502df680df1c60fdc90f9cacb24df9c3c402df93f240001ffaba24dfab3c302dff1f1c90fb40001ffac924dfcd0202dff1f1c60f90fab824dfab7002df153df3d3df1c80f90f1a2f110ff1df053dfe9f280f90f0c3df1b1f2210df1df0011f00c1f0ec3dfc6f21f21f021fc6f329df21f21f0c6f21f005cf1df35c11f311f6bdc3df3c6f21f21f3329df21f21f329dfc6f21fa3bf1df11fed4bfc3df329df329df21f21faf1df17b6bcdf7b6be4f6cc3df1c6fc6f1c6fc6f723e1a61dfed6e1f21f42af11fbe5dffd9c3df21f4fd9f1df0700001ff0c7f032f00c1f7c3df21f05090e050e08f1df3700001ffac7f229df5cc7f70f21f1e39b9c7f3db3df3a 34))) (by decide +kernel)
def Zfr : List Zk := Zo Zg 256 9 [0x140420102c0c32,0x14041808782c0c32,0x14041844082c0c32,0x14041808104c0c32,0x14280418104c0c32,0x7004180810240c32,0x2804180810240c32,0x4680810240c32,0x4200810240c32,0x38040810240c32,0x28041810240c32,0x4180878240c32,0x41808cc100c32,0x1404200878100c32,0x1438040878100c32]
set_option maxHeartbeats 0 in
lemma Zmk : Ze Zh Zfr := capStep Zy (Zn 362 808 0 (Zb Zj 189 (unW 0xd20001ff712df6bdcbd3df63f63f02f63fd20001ff612df6bab5d4d3df0efd630001ff2512df17b4bdd3df0e121cb0164df42f4c4c20102c1df1100001ff27b4b600001ff0e12cb4cdf0001ff61f4c4c2243fbd98fbdbd13d3bf041f3e9dfcd3df7db02df7d453df80fbdbd32fbdbd80fca0001ff53d2c3df9980f80fbd0df0001ff5bd3df08b07da02df7d353df80f3d65c060001ffca0001ff33d1c3dfb3f9bdf0001ff3d90001ff6acb3df7d902df7d253df80f660001ffd8f320001ff34c4cb3f4c654df34c4ca4cf02df000001ff80f98f300001ff6d23fe02df753df80f47f4c72fef0001ff6d3df1cdc780df802dfd10001ff1c60fdc8d4e0001ffd0f793f655df2b7c41efc20001ff1c9ffdf90f824df75d102df5c680dfb60001fff1f3a0001fff1fb50001ff15f3dfddf3330001ffab124dfab 39))) (by decide +kernel)
def Zfs : List Zk := Zo Zg 256 9 [0x1428041878100c32,0x14041808b8100c32,0x4189008100c32,0x1404684408100c32,0x1404204408100c32,0x1438044408100c32,0x1488041808100c32,0xbc041808100c32,0x14a8046808100c32,0x1428046808100c32,0x1470042008100c32,0x14a8042008100c32,0x1428042008100c32,0x1450280408100c32,0x1428041844100c32]
set_option maxHeartbeats 0 in
lemma Zml : Ze Zh Zfs := capStep Zy (Zn 362 808 0 (Zb Zj 106 (unW 0x6e3dfdcdc1c82f3bf98f60f8331eff71df3d0e3dfe3ffd4fd360f89ffd60f98f89fe71df4e3dfe3f7473881df21bdbd6120e12040c4f400f97f0e1060fdc8e3df474974df491df3e3dfdc1c63f2b391df2e3df93ffd291df1e3df1c71b1df2101fdb2e3df120e1474df031f2b682010660f90f1d80df1716bdccd3df82f82f5021ef 17))) (by decide +kernel)
def Zft : List Zk := Zo Zg 256 9 [0x1508280418100c32,0x14280468100c32,0x14280420100c32,0x14502804100c32,0x140418083c102c32,0x1404186008102c32,0x1404180810e032,0x4186008102432,0x140419ec081032,0x4189c081032,0x1470041860081032,0x14046860081032,0x14042060081032,0x14380460081032,0x418081024e6]
set_option maxHeartbeats 0 in
lemma Zmm : Ze Zh Zft := capStep Zy (Zn 362 808 0 (Zb Zj 210 (unW 0xa22df2163df24bf8f811df7bb11df4bf8f811df9e2af3df9e2422df07f5d080df0e2b90f80e90f2b6b07f0f3df90f2bc1f5322df5c85dc70df8c70dfb70df6b6bce3df3222df2b5d660df2b90f90f890f6bb3f90fed5dfee9df32b6f3df90f90f6e5dfee9df4a41ef4a41ef122df62b82f70df2b88f70dfe1f0e8e70df1f70df1814b2114f7bf00df7f3df2b82f00df11f00dfdb1df112b5f3dfc8f1c8f87ddf887ddf0e171022df1e53df2690f3d90f190f00f1290ff2f0e12f12df1740001ff164b117b217ee3df3e1e12df7bce3df655df2b11d12df614f90f1c79f2c1104941ef4941ef780df25f25f6b780df73f24f25f780df990df4bf1b9941ef89f89f5c25f04f25f24f6b73f24f89f34bf1bec25fec98f070001ffec82f382f82f7e3df1c82f 37))) (by decide +kernel)
def Zfu : List Zk := Zo Zg 256 9 [0x1428041808100c6e,0x14042008100c6e,0x14380408100c6e,0x14041808102c6e,0x14041844082c6e,0x4180810246e,0x4189008106e,0x1404204408106e,0x1438044408106e,0x1428041808106e,0x14042008106e,0x14380408106e,0x14042008100e7a,0x14041808102c0c56,0x14041808104c0c56]
set_option maxHeartbeats 0 in
lemma Zmn : Ze Zh Zfu := capStep Zy (Zn 362 808 0 (Zb Zj 296 (unW 0x632df87f6c8d934df6c75d1c87f6cac6c735c330df3c1f4fdfd32da41b5bfd8fd1b3cf22df2b1ef0f2bf0f44f0e2b45fec55df0f2b44f545fec2b004df5f0f2bc1f63f563f2b63f55e22dfd1fd1f85cd1f44f844f8d1fd1f8be0df36bd1f3be0df844f86bff3df3d1f3fd8fd8fd33d22df82f0df45f44f0e82bc2f2f0df98fec885821ef614b45f104df1782f691df2b5f0f2b804dff0f1e2b45fec2bf0f883ddf2b551c2b5c1f591df835c88704dfd1f88be0df88d1f3893f832b1df2162b8222b88de0df704df0e8201fe1c22df1263df24b09fee0df7b1f0df504df09fee0df0e132f0e13e28e12b163ddf1c86f1c48f48f81c2b27f1c1b22df17b6bcdf7b6bdbf2af11c1122e1fec44f2bef3df82e175f0f44fec0e5f0f2b63f563f2b63f0e505b63f43b2b60f53c35c44fd1f0e3d1f3fd8fd8fd332dd1f41b5b04f860f33c44f98f1782f47dc 42))) (by decide +kernel)
def Zfv : List Zk := Zo Zg 256 9 [0x4180810240c56,0x2804180810240c56,0x1404184408100c56,0x1508041808100c56,0x142806cc08100c56,0x1428042008100c56,0x14042008100c56,0x1450280408100c56,0x14500408100c56,0x14041860081056,0x14fc0418081056,0x1428041808100d0e,0x1428041808110e,0x14041808110e,0x1404180811a80e]
set_option maxHeartbeats 0 in
lemma Zmo : Ze Zh Zfv := capStep Zy (Zn 362 808 0 (Zb Zj 201 (unW 0xf42df03b4b032f0073b5b5b03c0e3b71424845f44824ec814df480e14140e17e7e32df413f45f4b1e4c2fed4843e9df64645f4782f4bed4782f47dca941ef4b13f42e4df442e4df90f90f2e4df490f4bf04df2e4df490fd32df2b4bea0df84890f890f4be04df7790f1d61df87fb32df87f24f24f0c0001ff87f24f851df87f4873f25f851df41b1b60f7cfb3dfc61dfed425fa32df5c24fa04dffd4fd8fd2dfd41b5b5bfd04f1b60f3fd24fbe5df4489f0d41ef24fed482f671dfd04df74791dfc04df1c72b17932df763df72fed114df6d47f6732df6563dfbd72fbd4c014df4c4c54f0994cfb0b11020 30))) (by decide +kernel)
def Zfw : List Zk := Zo Zg 256 9 [0x280418081024740e,0x558081024740e,0x420081024740e,0x3804081024740e,0x418f00810740e,0x2804180810242c0e,0x45c0810242c0e,0x4200810242c0e,0x38040810242c0e,0x4184408242c0e,0x1404180840102c0e,0x41808ac102c0e,0x14045c083c102c0e,0x140420083c102c0e,0x143804083c102c0e]
set_option maxHeartbeats 0 in
lemma Zmp : Ze Zh Zfw := capStep Zy (Zn 362 808 0 (Zb Zj 224 (unW 0x603b1c2c51f0e52df628f93fca0001ffb6f601c006f06fc52df00440001ff1c12e05f0001ff5c0df1e0c1fed7df9e3df001010a52df6ac1c1cd90f01f941eff941ef686f1c48f48f61c21c32fe14df32f2111c0e1952df0673df0a2f0e01c610001ff0e0990e00b1e0c1fa84df0506b552df6b273dfa2f93fe40001ff35caef0001ff9bab1f3d3df9dc74df3db3df752df0473df00a2f1c610001ff05c2e0884df030652df373dfa2fed86f0b6dae0001ffea41efea41ef6941ef6941ef65c58adf0e37f720001ff58adf037f0ad0001ff2cfaf3df2237f22452df0173df0b1f032f1e037f710001ff0990e00b00c1f0684df0506b052df6bd63dfb1fa5cd76dfc40001ffaef0001ff9b17f4c3df40fb74df3cb3df252df0f63df00b1f05c37f710001ff1e0484df0a0152dfc9fb1fed58adf0b6d384df 39))) (by decide +kernel)
def Zfx : List Zk := Zo Zg 256 9 [0x418088c102c0e,0x14045c0864102c0e,0x1404200864102c0e,0x1438040864102c0e,0x14041808d0102c0e,0x4189c08102c0e,0x14045c6008102c0e,0x1404206008102c0e,0x1438046008102c0e,0x4189008102c0e,0x14045c4408102c0e,0x1404204408102c0e,0x1438044408102c0e,0x1470041808102c0e,0xbc041808102c0e]
set_option maxHeartbeats 0 in
lemma Zmq : Ze Zh Zfx := capStep Zy (Zn 362 808 0 (Zb Zj 160 (unW 0x981df0472df003021ef724df01c12e0c4f4001010372dfac1c43bdc46ca91df072df03bdd0df0cbfbd0df2bfc004df5991dff62df7dcbfff3df3891dfe62df03cbfef3df33b1df0d62df00624df0e01c10e031f2b1e01010603b27f2b07f90f5b62df9b0001ffdfddfce3df36027f90f306f06f962df00abf001c10e066f2b1e0be3df01010662df424dfac1c17b0df13b1603be2f27f11f10f21f5262df4b124dfdfddf21f36027f21f306f06f062df00324df1c12e050fe7f1e01010 24))) (by decide +kernel)
def Zfy : List Zk := Zo Zg 256 9 [0x1504045c08102c0e,0x1428045c08102c0e,0x1504042008102c0e,0x1488042008102c0e,0x14a8042008102c0e,0x1428042008102c0e,0x1450280408102c0e,0x1428041844102c0e,0x14045c44102c0e,0x14042044102c0e,0x14380444102c0e,0x14041808782c0e,0x4184490082c0e,0x1488041844082c0e,0x14045c44082c0e]
set_option maxHeartbeats 0 in
lemma Zmr : Ze Zh Zfy := capStep Zy (Zn 362 808 0 (Zb Zj 188 (unW 0x5c2b2b63ddf1c86f1c48f48f81c9ffdfe16df2b27f1c8ffdff60001ff9ffdf2b86f1c1c93f626df6e0001fff941eff941ef2b86f1c48f48f81c63ddf1c2b127f1c17c41ef7c41ef66bcdf5021ef27f27f130001ff11c127f20d0001ff1001ef1001ef924df290f127f117e91df5382df1e063ddf1c1c048f1c86f1c1c0e083ddf0c1f527f1c0d91df3282df35cdd0df30cdfddf93f93f362bdf93f93f74fa204df33dfddf93f3c91df3182df05c0063ddf1c1c086f1c48f1c0327f1c0b91df082dfdd0df3bed86f1c1cbd0df98f104dfe61dfe72dfed86f1b094dfd72dfacbe5df62bdf1bf84df081dfc72df724dfe3f62bdfbc3b72dfac93f91fe84dfa72df40f93f4a14df3e4df2e4df3872dfaced86f1d0dfd84df772df1c403e4df2e4df3 36))) (by decide +kernel)
def Zfz : List Zk := Zo Zg 256 9 [0x14042044082c0e,0x14380444082c0e,0x4180810d40e,0x142804180810e00e,0x1404200810e00e,0x1438040810e00e,0x1404180811ac0e,0x1404200811dc0e,0x418081024f40e,0x280418081024f40e,0x4180810244c0e,0x2804180810244c0e,0x1404180a70104c0e,0x1404180864104c0e,0x1404186008104c0e]
set_option maxHeartbeats 0 in
lemma Zms : Ze Zh Zfz := capStep Zy (Zn 362 808 0 (Zb Zj 249 (unW 0x60e2f2b13be2f160e2f11f21f6b0e2fb51df0d82dfb73dfcbed734df0b6dc82df0a73df00cb00634df0099000b0e0e2f10b82df973dfcbed334df0b6da82df0873df00cb00234df0099000b0010982df35c330dfa3fdf34bb0df32f2da41b5bbb0df8a14df31b3c882df03bf24dfa3fdf03b32f32f0073b5b5b03c3b3be2f3b7782df0c00001ff00fbf1e02b07af005b003b3b02b3bc1f0f3df21f059c053c682df3c00001ff35cfbf382d7afa341b5b0c8acfbffe3df321f33ab333c582dfc00001fffbfed5cf43b3be04df21f6c482df1d00001ff24bf7f07b00c0001fff7ff7f001010e02020100e1de3df0e10110bd0df0e2b63ddf1c48f48f81c86f1c1c2b2bbd0dfc1f2b27f1c65c88dfddf93f62bdf93f8dfddf93f184df 36))) (by decide +kernel)
def ZfA : List Zk := Zo Zg 256 9 [0x1404184408104c0e,0x14fc041808104c0e,0x1508041808104c0e,0x142805e008104c0e,0x1405e008104c0e,0x1428042008104c0e,0x14042008104c0e,0x1450280408104c0e,0x14500408104c0e,0x14041844084c0e,0x15080418084c0e,0x142804180811680e,0x41808e810240e,0x418084010240e,0x280418091810240e]
set_option maxHeartbeats 0 in
lemma Zmt : Ze Zh ZfA := capStep Zy (Zn 362 808 0 (Zb Zj 210 (unW 0x8a2df683dfc5fed17d0bf34df6cf7a2df1583df27b7b6bf30df14f73f099144dffb1c2e1022090f4e126a2df1483df27b7b6b011df170001ff77f099c34dffb1e10976df22090f4e16cf21d92df6b3df6ed4ba0001ff43b3bf04dfa3fdf4e3f44e3f1c1ce3f41ce3f4e2f41c2ba3fdf8481c1c81c2b1c11ce2f81c071df8d9df82df8d91f91fa3fdffd0001ff8d491f825f531df41b1b91f1bac8d12fe2f990dffb3dff61df6ed41b73fe82df5c8da3fdffd0001ff48d82d1af41b5b5b8d0c1bac5d3dfe2f3fd992df8dbe5df41b4191df8d892df0e08da3fdf0e02b1e02b0e2fb51df0091df792df8ded41d0df771df592df0ed2cfe3f14614df492df0e2f3e4df4f91df392df03b0001ff1c2b0304df 35))) (by decide +kernel)
def ZfB : List Zk := Zo Zg 256 9 [0x420091810240e,0x3804091810240e,0x280418086410240e,0x420086410240e,0x3804086410240e,0x41808d010240e,0x418097410240e,0x41808b810240e,0x280418600810240e,0x420600810240e,0x3804600810240e,0x280418f00810240e,0x420f00810240e,0x3804f00810240e,0x280418440810240e]
set_option maxHeartbeats 0 in
lemma Zmu : Ze Zh ZfB := capStep Zy (Zn 362 808 0 (Zb Zj 290 (unW 0xa1dfdb2dfb93dfe6f10b0b98f8af32f86f404df0b1df8bcb2df8ba93df8b995f8b0b08b95f83ddfe11df32f8b5008b8b37fcbf0c1f5df3df8ba5ffa1dfabb2dfa993dfa95fa9b9dd30ea95fd76dfcbfa3cf3dfaaea1dfab2df893df95f20b0b98f28f58adfbf3df9b2df5793dfa5f908f50b0508f97ddf9a0df32f5509a0df56af50c1f3f3df0e58b2df3693dfa08f39b9dd335c36af3a08f2f3df0e37b2dfa1f08f10b0bed2bf014df2b2df0093df0e0b44df00995e0101b2df0f83df0e0a44df00992e05c37f2020e01000b2df1e83df2bdbd654f099844dffb10200e1da2df5b83df8bf4f340df9f4f50b055344dff4fe2fe2f55340dff4f521f050ca2df3a83dfaf4f39b9f4f36b244df3e2fe2f35c321f33aba2df983dff4fed16b0b444dfe2fe2f21faa2df5883df8bc5f411df9c5f50b055e34df32f550976df8bc5f506cf059a2df3783dfac5f39b9c5f36bd34df0e35c336cfa3 44))) (by decide +kernel)
def ZfC : List Zk := Zo Zg 256 9 [0x420440810240e,0x3804440810240e,0x7004180810240e,0x15404180810240e,0x8804180810240e,0xfc2804180810240e,0x1e42804180810240e,0x1082804180810240e,0x10404200810240e,0x17c04200810240e,0xa804200810240e,0x2804200810240e,0x5028040810240e,0x4180878240e,0x418088db0100e]
set_option maxHeartbeats 0 in
lemma Zmv : Ze Zh ZfC := capStep Zy (Zn 362 808 0 (Zb Zj 281 (unW 0x6f06f903df00954df5cbf7df20e050f50f4e010105c1df11b3df26b61f060dfcb160df754df61f060df3e13e28e121171df6db5f4a2dfb5f283dfed9b9b6d7cdb9b6d7ce50001ff9b6d8c0001ff8af9d3dfb5f3a2dfb5f183df99b9dd9b9bbe5df9b9b3db9babbf9b5c38af8d3df181df3fc2df3da3dfa9601df9bbc3b44dfbce3f9b3a5c33781dfaec2dfaca3dfa9021df9bbcaa44dfbc3aa83adf9ba5ca3aadc2df3ba3dfa9db0df9b3e4df3944df3e4df333e4df3a3e4df5c2e4df9b3871df8c2df6a3df7cedcbf32f714dfb71df7c2df5a3df7cedf90001ff414df6c2df4a3df1bfed29f114df4c2df02a3df090900c2f0b00154df3e0103c2df03af090900c2f0b00b50001ff3e05c574df1002a0001ff0a2df2a0001ffe73df96b9fbbd9721ef0b1bdf44df10bd20bd14c4c2a1df5fb2df5d93df8b9e6f50b05e6f83ddf5f0df0e32f51c46f08b0c1f5604df0e51a1df3eb2df3c93dfae6f39b9dd32fe6f93f46f35ca3504df0e3 46))) (by decide +kernel)
def ZfD : List Zk := Zo Zg 256 9 [0x153804180840100e,0x142804180840100e,0x14051c0840100e,0x1404200840100e,0x1438040840100e,0x1428041840100e,0x14042040100e,0x14880418083c100e,0x14045c083c100e,0x41808cc100e,0x147004180878100e,0x142804180878100e,0x1404680878100e,0x1404200878100e,0x1438040878100e]
set_option maxHeartbeats 0 in
lemma Zmw : Ze Zh ZfD := capStep Zy (Zn 362 808 0 (Zb Zj 356 (unW 0xac1df5c13df58b02f360df5e1f055b02f43b3b52b9cb5f8b51001ef55b24df8b02f55f0f55c6f559c1df3b13df35c02fa2de1fa341b5b02f8abab3b5fa3302fdfddfa24df3a33d1f33c6f338c1df3a13df302f33e1fa34d50df5b04f2bab9afa3302f824df731e700edf777c1df913df02f98fe1f4d0f3b6cd90001ff834df5021ef8c6f6c1df813df02fe1f4dcdc454dfec77cc1df2713df16b42f0cb020f42f260df002020e010100bb0102e1010613df35c2c33ae0001ff03405b0c2bcd39ffdf30303032c34f3df306b2c043b3b106af7d2dfa39fa5ccdcd92fcda39f15fa40df34a0001ffa3a40df3cd31d0001ff339fa3ab3abab3ab30d3df36af6d2df6bcdfd0fcd6b92fd0fc2fed3bd0f15f3e9df5f0001ff1d0fc40df16cdcfc3df6af5d2dfd0f6bcdfcd92fcdd0fd0ff0f05b5bcdcd43b3bd0f5f0001ffd0f553bd40dfcd90f9c59c9c560fec3df6afb9f5ccda39f46fa40df2d39f41b2cf34d0001ff3ac39fabab30eab360fdc3df6af3d2df5ccd6bcdf1bfab92faba740df4840df5f0001ff33ac740df90fab3abab360fcc3dfd03dfcdd0fc54df3b46c6cd9fcd6cb54dfd0f490f6c 54))) (by decide +kernel)
def ZfE : List Zk := Zo Zg 256 9 [0x1428041808d8100e,0x14041808d8100e,0x142804180a24100e,0x280418088c100e,0x420088c100e,0x3804088c100e,0x148804180864100e,0x142804200864100e,0x145028040864100e,0x1404180a74100e,0x14058808d0100e,0x14042008d0100e,0xbc0418099c100e,0xbc041808b8100e,0x1406d008b8100e]
set_option maxHeartbeats 0 in
lemma Zmx : Ze Zh ZfE := capStep Zy (Zn 362 808 0 (Zb Zj 255 (unW 0x5c00d80df5e030b81df2e0c64df1e0c4f43e010a81df005c037f02b64df00c4f41e06421ef6421ef0e06021ef6021ef104e2df5c24feb0df42deb0df41b9bf40f3a14df31b60f3e2dfec4abaec4d50dfe50001ff3ec3360f03b3b19f0073b5b5b03c00e3b7271dfd23dfed6b470f1bd54dfe2f21fc23df11fbe5df6b470f1bc54dfe2f21fdb11f043b3be2fe2f21f06f06f9c0001ff830001ff0e50fc3fc3f050f00c3f08b0500c3f0500905c1f9c5059c50503a41ef3a41ef9c0001ffad2df0e50ffaf050dfa050dfa5c50fa6b0001ff3050df350f3324df39a3ab3ab3ab3a3306f06f9c0001ffa8f50f650fe7fc3fc2fed0c3f864df3e9df20c3f10c3f0b14c6c1c1dff13df7ced9af46c3b6c934df4329df6c0001ff8d2dfd0f6bb043b5b5bd90001ff3c3b16f0001ff73b750df6c171d3dfd13df664dfed3b46c 40))) (by decide +kernel)
def ZfF : List Zk := Zo Zg 256 9 [0x14a8042008b8100e,0x14042008b8100e,0x145804188008100d,0x419e808100e,0x140421ec08100e,0x143805ec08100e,0x2804189c08100e,0x4209c08100e,0x38049c08100e,0x148804186008100e,0x420449008100e,0x3804449008100e,0x2804189008100e,0x4209008100e,0x38049008100e]
set_option maxHeartbeats 0 in
lemma Zmy : Ze Zh ZfF := capStep Zy (Zn 362 808 0 (Zb Zj 372 (unW 0x5d6b1dfee2df2b0033f031f0e2b33f02b02b0033f00902b02bc1f31f50502b3e3df505d5b1dfde2df31f831fad6f85c31f8d6f87f0df3d6f831f39a84c0001ff3d6f831f3a82e3df33ab1df13fce2df31f0e82bc2f8003fed0883e9df1003f0b1bbf6e3df3bf2b8b1df8b50e2b33f02b8b883ddf2b0551c2b0c1f2b804df2b53bf87b1dfa388d6f885ca8393f838704df832b043b3b06f06fbe2df2b0018f066f0e2b18f02b02b0018f005b0001ff02b02bc1f9c50502b9f3df9c9c503a41ef3a41efae2df66f866fada0df85c66f8da0df8ca0df3da0df866f3a0fa8b5f3ab866fab3a88f3df0eab3306f06f9e2df66f0e82bc2f8018fed0883e9df1018f46f1214df8f00df86c6cfb1df2b5810df2b374df02b5b2b43b3b2b080e97ddf2b5810df2b00c1f2bf0f2b52b55eb1df835c82d274df610df841b5b3c610df510df383388d1f838330c1df2162b0e02b080df0001ff0e80e01001010100e101500001ff0e102ccdf4b0351df1b1e07b14f4e058fa74df5e2df5cd80dfbd5df42d701df41bbe0001ff31bac0e3df3fd381dfc64df4bce3f 51))) (by decide +kernel)
def ZfG : List Zk := Zo Zg 256 9 [0x147004184408100e,0x148804184408100e,0x16d4041808100e,0x1538041808100e,0x16c28041808100e,0x14c28041808100e,0x14c041808100e,0x1470046808100e,0x1488045c08100e,0x167c042008100e,0x1470042008100e,0x1488042008100e,0xbc042008100e,0xa8bc042008100e,0x1508042008100e]
set_option maxHeartbeats 0 in
lemma Zmz : Ze Zh ZfG := capStep Zy (Zn 362 808 0 (Zb Zj 305 (unW 0x971df434ed0001ffa4a5c5b3c4bcbc334814df432af4f81dfa3a445c4bc4c64dfbc3e3f43437be81dfdf2df49b45cc4f9b44a4c0001ff49b39a49b4c4f32c0001ff3a49b4c4f35e3df33cf2df46d0df91f5c5b45b1e4d80df91f9e0001ff48d91f4fd8e3dfbf2df4870df24f5c5b45b1e4ab24fcbf4540001ff24f4fdfd34aa5c5b44bc419fbc34334331e05c5b05b0e040041e0408f2df4ecec5b45b1e4abec4e44df4ececee9df0e7ee9dfee9dfc71df21004033f408040674df480bb0e04010104041e10d71df13f3f2df4003fbe0001ff1e4c2fed0843e9df0b4003f4bbf7e3df06f06f2f2df4018f5af1e4c2fed0843e9df7a0001ff4018f4314df46c6c1f2df40d0f5b45b3c4c2f3b1d0f4d44df43bd0f470e03b5b05b3c3b9721ef0e3b400e3b0e76a1df2b043b3b098f8626df1c904df5a1df2b474df4dcdc32f1c7 40))) (by decide +kernel)
def ZfH : List Zk := Zo Zg 256 9 [0x158c700408100e,0x16d8880408100e,0x1450fc0408100e,0x1451080408100e,0x41808c0102476,0x418083c10242e,0x140418083c40102e,0x418083cac102e,0x14280418083c102e,0x14045c083c102e,0x140420083c102e,0x143804083c102e,0x14041844083c2e,0x41808c01026,0x418083c1026]
set_option maxHeartbeats 0 in
lemma ZmA : Ze Zh ZfH := capStep Zy (Zn 362 808 0 (Zb Zj 262 (unW 0x400001ff15b3df26be5f0cb0984dfe5fe5f101e1001011010e02020110400001ff14b3df26bd5f0cb06bd5fd5f101e100101010e026cf0201106163ddf1c86f1c48f48f070001ff1c1127f1c243f0001ef0001ef084df733df002c00c1f1e01c284df0e02c2c0e051f003d133df5c2c64b41f93fe8f3aac0dfe84df9c0df533df05c02c001c084df2e0433df2ced86f51fd84df5e41ef5e41ef333df004bc1fed7df170001ff1c13e0c84df5c0df1e0233df64bf90f2c1c1b84df033df03b3df0059f1c12e0884dfe5f1e0f23df02b3df0075f05c37f21e0484dfd5f0072f4a71df47c44fd0001ff13f45b426f87c426f44db4514df371df4403df444a0001ff13f45b4ba0df805f44b34dfba0df4990df571df42e0444e0c1f400d41ef0d41ef203df4ecec44ecec254df32f4ecec4463f63f 39))) (by decide +kernel)
def ZfI : List Zk := Zo Zg 256 9 [0x14880418083c12,0x14280418083c12,0x14045c083c12,0x140420083c12,0x143804083c12]
set_option maxHeartbeats 0 in
lemma ZmB : Ze Zh ZfI := capStep Zy (Zn 362 808 0 (Zb Zj 149 (unW 0x7dd33df2c0051f0a5f00e2c51f51f059c05c1f9c59c059c0a84df050051f050507dc33dfa9c0dfa5c1e2caac0df5d9c0df3aba3ab3ab3abab3984dfa39c0df32c32c337db33df00a5c02c2c0a060ab2c2c3603032c36b0884df0e0308ffdf30307da33df2051f2c62cb2f51fc2fed051fa0f3e9df6c10e6c784df1051f043df1e02c02c00c2f6c0001f013e0194df 18))) (by decide +kernel)
set_option maxRecDepth 16384 in
def Zuk : List Zk := (((((ZhI ++ ZhJ) ++ (ZhK ++ ZhL)) ++ ((ZhM ++ ZhN) ++ (ZhO ++ ZhP))) ++ (((ZhQ ++ ZhR) ++ (Zfk ++ Zfl)) ++ ((Zfm ++ Zfn) ++ (Zfo ++ (Zfp ++ Zfq))))) ++ ((((Zfr ++ Zfs) ++ (Zft ++ Zfu)) ++ ((Zfv ++ Zfw) ++ (Zfx ++ (Zfy ++ Zfz)))) ++ (((ZfA ++ ZfB) ++ (ZfC ++ ZfD)) ++ ((ZfE ++ ZfF) ++ (ZfG ++ (ZfH ++ ZfI))))))
set_option maxRecDepth 16384 in
lemma ZaU : Ze Zh Zuk := (Za (Za (Za (Za (Za ZnH ZnI) (Za ZnJ ZnK)) (Za (Za ZnL ZnM) (Za ZnN ZnO))) (Za (Za (Za ZnP ZnQ) (Za Zmd Zme)) (Za (Za Zmf Zmg) (Za Zmh (Za Zmi Zmj))))) (Za (Za (Za (Za Zmk Zml) (Za Zmm Zmn)) (Za (Za Zmo Zmp) (Za Zmq (Za Zmr Zms)))) (Za (Za (Za Zmt Zmu) (Za Zmv Zmw)) (Za (Za Zmx Zmy) (Za Zmz (Za ZmA ZmB))))))
def ZfJ : List Zk := Zo Zg 256 10 [0x14a8041808100cc9,0x14041808100cc9,0x1404184408100c7d,0x14041808100c7d,0x14041808100c1d11,0x14041808100c1ced,0x14041808100c481d,0x14041808100c301d,0x1404180810b40c1d,0x14041808102c0c1d,0x140418082c0c1d,0x4180810240c1d,0x41808240c1d,0x1404180864100c1d,0x1404188008100c1d]
set_option maxHeartbeats 0 in
lemma ZmC : Ze Zh ZfJ := capStep ZaU (Zn 362 515 0 (Zb Zj 833 (unW 0x20f60001ffd90df0bb0fd0df064f071f1b71f05b03cb41df207b015fd90dfb41df07dfd0dfe9f00361df0100c81f0c01112f010101b41df10640f1110001ffd12df10fd0df00d33df0e00e1011e24bc0f69f227b10f4bc0f69fbb1621e11b15b13c0e173f0e11bf21e110f0e169f0e17a0001ff1125e1530001ffee14b90b7b0b6b9dddb0b9dd4a0001ff950001ffdb0b9dd5af640001ff6c0001ff430001ffdb0b9dd0d0001ff750001ffbb0b0001ffc20001ff4b90b7b0b14f9dddb10b0b91dddd3a0001ff164b20b9dd246f10b1dd1440001ff4c0001ff1140001ff1126191a0f1bbbb1153fcc0c0c6b0c0c53f83fcbccdb0c0c53f83f83f01f1bccdb0c0c53f83f6bcc0c0cbbf600001ff4b5d0001ffebaafc40001ff83f53f83f6bcc0c0c8b0001ff6740001fffaf0b0001ff440001ff00206b0c020cb06b0c0c53f0683f4bf041f0cc00c10c070f640001ff11bb083f00cf01b05b5b2cf0c3c0101010c1b50001ffca0001ff13a1df04b222df11b50001ff083f2e01011fd0df00100204bf41df0207b04bf41df841df062100e51df01014b0bb020101b05b00c3c0e1070f11010100e14b1eb0e101007931ef0e01013a31ef3a31ef1120d204f6b460df04f2970dfcb0d5d460df04f16970df6210d0d104f16e8f1970df7171716f1eb1710001ff7bb2970df7bd0001ffcb1b75b5b710001ff460df3c76e0001ff116f1170001ff7970df2161460df1b3f12af1712f4b170023c4b94f3c207b04b94f3c062100d2f013c160171717172f7a0f0e1bb027101b75b13c711db712e03c01017101e24b7c9e0df0e27b56f4b7c9e0df1620e156f1e16500001ff06fe1bbbb1e1a0f5f0001ff1e15b5b113c4e11e24b7c49f227b49f4b7c741df1620e149f1e1800001ff112717171170e176e13a31ef3a31ef11bbbb0e1773f1176b3df5b6b3df13c77f0001ff117eb0e12fc274f4bb0ffc2df0dfdf0df7bfc7db0f74f1621fc174f164b121fc174f175f11df0df2100f1b0f1a0f75f7b17d11222b84b2b8117b21e1fc0e174f18228fc5d88ee15d03fe124d1b2d3f4dd3f71f1b2b01df4d71f1b5dd3fd3f1621df3dfa831ef4d1b1d3f161211b1d3f172f11b01df214b4dd3f17b11b1e104b2100204014d3f04d471f0201400f0471f040f4d3f010df3dfa831ef1040101014104041e101001004041004 107))) (by decide +kernel)
def ZfK : List Zk := Zo Zg 256 10 [0x1404186008100c1d,0x1404184408100c1d,0x1458041808100c1d,0x1504041808100c1d,0x14a8041808100c1d,0x1428041808100c1d,0x14042008100c1d,0x14380408100c1d,0x14041808640c1d,0x4180810240c35,0x41808100c35,0x14041808102c0cb2,0x14041808100cb2,0x4180810240c96,0x1404180810304a]
set_option maxHeartbeats 0 in
lemma ZmD : Ze Zh ZfK := capStep ZaU (Zn 362 515 0 (Zb Zj 718 (unW 0x2a1dfc8fdcc8f04f7b60f04fc8fa20df6b7bdc4b60f04f1621dc104f1240001ff4e73dcdf17e7f82df0e7210df1e71a1df2650001ff24be01df07b04be01dfe01df00101020021f202601012140f2210355df211200b092fb022242df00a1df03b3c3c6b3c3c2d0cb3b6b3c3c0542df003b3c3c107e7bb0e7c43df0e75b3c1e7f91df007b0f2f01f1e03b01fac03c40f010e03be0fac004b90b7b0b4b9dddb0b9dde1fe8fdb0b9dd17f59f17fd7fdb0b9dd632dfd91dfbba22df691df4b90b7b0b3d9dd20b9dd2170001ffdb20b0b99dddd73f266b20b9dd259f2217f22af2629217f2bbbb0e2830df269f4bc0f69f2830df7b10fdbc0f69f14b830dfeb211beb1eb100feb1830df21eb1ebeb1eb830df2161c0f1dcf11eb115b5b96f4d1b96f161df0e5b4d4d1b96f9d161dfe50001ff161df0e5b4d4d1b4d1b9af9d940001ff96f161df5b5b4d1b0d0001ff310001ff29f1d0001ffe00001ff161df96f161df5b5b1bf4d1b4e0001ff750001ff0b0001ff591dff5f1b5ba9f1e5bf5fd41df9bf1bf5f9dd41dff40001ffd41dffaf1b1b0e5b9af9d730001fff5fd41dfe9f1b5b5b0d0001ff310001ff29f1d0001ff210001ffd41dff5fd41df16f1b5b5b4e0001ff750001ff0b0001ff491dfbb62fbafbaf62f4d1b62f88f5b65b30f3c88f4d30f99f1b62fbaf4d1bbbf30f88f62f9dbaf450001ffbaf1aaf0e6850001ff4d4d1b4d1b30f88faaf9db30001ff62fbaf11d0001ff6b30001ff4d1b30f88f1d0001ff210001ff29f1d0001ff410001ffbaf62fbaf6b0f0001ff1b00001ff16f4d1b30f88f4e0001ff750001ff0b0001ff600001ffbb043f210020205b13c04dd3f71f02011660001ff04d71f0bbfd3fd3f046f2104d1b10101b50001ff0100e10103e101001010e010101bb12121b225b13c14d4d1b2211660001ff14d1b7a0001ff5b0df5b0df143f21e170f1e11b1e1b30001ff1e19cadf04fe1bb0861df0d9bdf00205b03cd01dfa0f4d78f78f02012f06660001ff7b4d07a0001ff78fd01df040f861df77f00e1b0101b010112f01010673f101d01df1110001ffe12df10861df001001d33df017931ef011e26bb0ffcbb17b21e11b15b13c10e27bfc79fb0f74f143f20e1fc0e170f05f7e1630001ff04fe11e26bf3f7cfbb17b21e11b15b13c1227ba6f1bff3f7cf117f20e1a6f2e1e1f1e146f4e1dc0001ff1eb02fe1 108))) (by decide +kernel)
def ZfL : List Zk := Zo Zg 256 10 [0x14041808102c0c4a,0x4180810240c4a,0x1428041808100c4a,0x14042008100c4a,0x14380408100c4a,0x1404180864104a,0x14041808102c0c32,0x4180810240c32,0x1404180878100c32,0x1404184408100c32,0x1470041808100c32,0x14a8041808100c32,0x1428041808100c32,0x14046808100c32,0x14042008100c32]
set_option maxHeartbeats 0 in
lemma ZmE : Ze Zh ZfL := capStep ZaU (Zn 362 515 0 (Zb Zj 673 (unW 0x3b1df820dfd8f60fa9f22f22f60f22f820dfd8fd8f3d64f24f820dffcfd8f7d24f60f22f64f6b350001ff820dfd8ffdabfd60ffdfb0001ff0eab452dffd2d820dfd8ffd453df282df1bfda23df9af842dffd2b1df560dfec60f22f22f60fec560df960df7d43fec460df60f460df560df070001ff960df3dec60f22f12f250001ff4e7292df2e7560df0e7b7f0e7923df0e71b1dfc8f47f47f22f00f60f04f0d99f89f47f3101efdc0d3d780df16f88f6b1660001ff0d5cf16f47f1786c250001ff62f47f43b30f4182df8823df642dfd61df0e15d212104f0d71f12af0d71f6b1df3dfdc1217170e12014170743b38f4082dfd3f0e100b1dfc8fecec22fec60f04fec4511ef47fec47febececf9fd50001ff1ecec1e7192df77e60df1e7dcf477723df7a71df116b159f211dc104f240f43f31cdf1f2fb62df1217170e122a43dffcb0f2bb72df811a50001ff15b1df17b4b616211dc104f1eb40f211cdedfa62df715e727cb7923df68f2e76300001ff6630001ff7b80f54fdbcbbd17f80f54f1bd154f162bd254f2450001ff14c14ccb0001ff0e15d11c42df2013dfcb0b4c99072df80ffb4cb13df1aaf16b4c22242df4c6aa1df7b19bdf7b6b580df6bb3ff2fd7f1c8f53f1bfdc22f60f950001ff04f53f1b3df6af1640001ffebb30001ff1720ce0001ff3be0fac700001ff0c3f0001ff1c20001ff0ebeb2dfeb7078a1df100204b69f0207b04b69fe4f110100e1e52df13dcdf057f57f10ef7df057f057f1ef7df03dcdf157f002707171177a1df11f00d2f096f094f11f94fd2fd2f005d051f4df00d2f0505051b4df63f50559f63f57f162df9c5f0f096f05b594f0d2f03b0043df5942df06a1df2df5f2da9f94f94f11f94f2df5f4b330df2d4ba3330df394f3db2da3fd394ffd359ffd57f062dfab32d2df5faf9f31bfd5b394ffdf33df3842dffd5a1df2d0d2f94f611f3cd2f99feb4df0d2f6bcaf4b10d2f17676b59f82f57ff9f6c62f62f14173d743b488642df4a1df1c40001ff24bdd07b0a0fddfb0011f4df010e02020100e19d157f2e10100b011fb011542df0bb0203a1df007d0f2f12e094f11f03c152df57f0110170e03b101100100707 100))) (by decide +kernel)
def ZfM : List Zk := Zo Zg 256 10 [0x14380408100c32,0x14280418100c32,0x14041860081032,0x14041808100c6e,0x1404184408106e,0x14041808106e,0x14041808100e7a,0x1428041808100c56,0x14041808100c56,0x418081024740e,0x4180810242c0e,0x140418083c102c0e,0x1404180864102c0e,0x1404186008102c0e,0x1404184408102c0e]
set_option maxHeartbeats 0 in
lemma ZmF : Ze Zh ZfM := capStep ZaU (Zn 362 515 0 (Zb Zj 666 (unW 0xa20001ff12d1df16b1e8f0113b10c20cb09d74f43fdbf1db2df211bd0df1822ef0001fffcb0f2b4b0001ff81992df7e1b4f16b1cb0113b10c600001ffcaf1108dedf1122bf0001ff07ff3f2b5af81b3dfc82df2e17fc1df164b13d0113b10c1c00001ff11636df636df8dedf1122ee0001ff10fc0f11f4c2dfe4f0157f01e17ec1df164b160113b10c1a10001ff1f2f0e10227b51f5e0001ff2c5b0001ffb2f10101b2f10cf10a42df016a10001ff6d22df6ba2f0cb0cba2fe5f0010f2fb20001ff1100202208d0001ff00b0997d0001ffa2ffb0bb083f0101e5f1362df101070fe53df11ef0001ff06a10001ff6b22df6bb1f0cb0cbb1fd5f0020220e02a9f0857df720001ff22cd0001ff00b0993d0001ffb1ffb0202d5f216f202d42df070fd53df12242df0eb1df0ddcea0df651df0d0ddcea0df651df0ddc5d87f751dfea0dfcb651df0ddc87f751dfdb14f0e70d2e7ea2df2e7bb0e70d0e75b5b1e71b0e710e7db1dfea0df651df0d64b87f751df0d99feb4dfdc0ddbcafcbdb14f0d651df8d0001ff46c48882fe20001ff62f651df43b30f49a2df81b47f47f82fe23df920001ff10020d2fd2f020d2f02a2df401df301df010e0101071b4df710e71b4df1e7177bb0e710e75b0e710e710e7ab1df2210df2210df4b44fdbf2210df7b45f3d44fdbf14b2145f1dbf1992df1717171717b71df11222b84b2b8117b21e145f0e1dbf1822845f6b831cdf84e1f2f4bae11e24b44fec227bec792df44fdbf7e10e710e710e710e710e7bb0e710e75b0e710e710e77b1df207f2b8db2b8101fe70dfeb21eb1881b3dfe70df81b3df07f3d81b3df8162107f1816111b3df41f277b7a0f2b711789f47f89f47fdc89f47f12f780df88f0d0d3101efdc89f3bf47f46f12f0d0ddc780df88f6c47f82f16c82f6cdc6c82f6ce40001ff82f89f82fec3bdc77f780dfcaf82f872df82f4b1df60f22f0d0ddc080dfa90df22f60f22f0e0ddc080df14fa90df60f22f0d0ddc15f350001ff9ca90df63f60f22f63f9cdcfb0001ff0e9c552df63ff0f080dfa90df63f5b5b22f60f22f63f0dec3bdcb23df9af942df63f 97))) (by decide +kernel)
def ZfN : List Zk := Zo Zg 256 10 [0x1504041808102c0e,0x1488041808102c0e,0x14a8041808102c0e,0x1428041808102c0e,0x14045c08102c0e,0x14042008102c0e,0x14380408102c0e,0x14041844102c0e,0x14041844082c0e,0x1404180810e00e,0x1404180811dc0e,0x1428041808104c0e,0x14041808104c0e,0x418091810240e,0x418086410240e]
set_option maxHeartbeats 0 in
lemma ZmG : Ze Zh ZfN := capStep ZaU (Zn 362 515 0 (Zb Zj 716 (unW 0x330001ff1532df24b140dff30df7b340df3d140dff30df110b0e1fb0e1df2df11636df1636df2e13e24e157f1e121330001ff1432df24b211df011df7b411df6b211df011df110b0e1fb0e1cf2df6e1bb10e2455df0e27e1355df2114bfd1df03b8d0cc8d3b1af0cc3be1f8da51df51edf04bf0cc03b8da51df070f00f0bb0831df0cc03b3b5b5b3d8d3c01bcc0c01af0cc3b8da51dffe2dfc62df636df601de2df704bed1df1af0cc64b8da51dfcc99feb4df3bcc70fcaf51edf4bfa0f47b4cc8862f831df41b3bcc30f44b81bccdc0001ff28f2a0001ff636df6cee0001ffdd1df10020d2fd2f020d2f05b0001ffab0df9b0df51edf01010011f4df01f4df10bb020103b05b13c0113b2df010103e101170b10001ff1142df100204b7cf0207b04b7cf3a0df010e010110bb06d0001ff210103b05b13c0110c010100e1b20001ff157f0e10eb0e1702bd0df2b8db2b8101f21bd0df1811cdf8f2fed0df108df8f2fbd0df9f5df9f5df4b8f2f82ed0df7bbd0df6c0001ff2b8121bd0df181aaf18dedf1f2fb62df563df1442df220001ff1bd1df100204b74f0110101111cdf0f2ff2f10108df0f2f09f5df1f2f0020e0ad2df74f31cdf010102e18dedf1f2f01109ddc1dfac00cc3bfc0df0e0face0fcccc3b0a50001ff0ace0f00cc3bf2f5d9ddbf0f06e0df05b5be0face0f0cc01b3bcc3bfc0df0ac1b4dfe0fcc3b4e0001ff120001ff6c2df0a0f463df9c9f0001ff0f0001ff09dcc1dff1f91faca9fe0fe0face0ff1f76f2bf91ff1f560001ff76f14f91fac0c1f5df5d9dec2df2df1f76f76f4cf61b91ff1f76f40f91face0f1e0001ff6b120001ffde0001ff852dfa0f363dfab9f0001ff3dbe0001ff9dbc1df00aca9f0e0fac06c0df01bf00cac0c0a50001ff0e0ac0f2f5d9ddc2df6c0df02d0df0253df01d0df06c0df070f0ace0f4e0001ff120001ff4c2df0a0f5af5e0001ff9f0001ff0f0001ff09dac1df20cce0f6ac0ccc99fed01efeb4df3bcc5cfcaf060001ff10cc108df85d62f5e0df41b3bcc30f40b0001ff816af862dfa0f163df6c642df810001ff06d1df0041f0e010071f1071f6d2df0df3df3b050adf108df11e071f3b71f38f4001010105d1df1e0e0f0ac0099fcc002af1e0f2fd00001ff0e0cc3b0a60001ff400104c0001ff0423df04d1df110b6f10cccb6f1e8fb6f2cf110b6ff2f1122141160001ff104b6f3bb6f6b0df42d2df5b0dfdb3df3b19cadf0e17 111))) (by decide +kernel)
def ZfO : List Zk := Zo Zg 256 10 [0x418600810240e,0x418f00810240e,0x418440810240e,0x10404180810240e,0x17c04180810240e,0xa804180810240e,0x2804180810240e,0x4200810240e,0x38040810240e,0x1404180840100e,0x1404180878100e,0x418088c100e,0x142804180864100e,0x1404200864100e,0x1438040864100e]
set_option maxHeartbeats 0 in
lemma ZmH : Ze Zh ZfO := capStep ZaU (Zn 362 515 0 (Zb Zj 712 (unW 0x29f8f1df11fc0f0e10f8b950dfc0f11fc0f0e10ff0f577f950df9c9c5b5c0f9c9c51b3b0e9c55cf9c55af8b5c0f510f10f55e0001ff5950df9c5c0f9c59c9c59c57f0cf9c529f7f1dfa250dfaa9fc0fc0f11fc0fa250df6b350df2d39d250dfabaab31bab5b3c0fabab36b5cfabab35afa3350df3c0f35e0001ff3250dfa3ab3abab3ab57f0cfab329f6f1df2650df10fc0f611fe4f10f99feb4df10f10fdbcaf62f4b650df6c141640f6c41b3b6c488dbd90001ff6c64f1636df636dfee2df10f636df650df176c6c57f3c0001ff6cdb31efdb31ef7a0001ff5f1df4b50fe7f7bc3ff9f50fe7f2c3f2e7f29d0001ff1c3f1e7f13c2df1bb21eb1eb1eb1211091df1b12df11e26b68f68f22cb360dfdb68f68fbb1e1f21e13b15b13c0e1eb117af22e1cdedf0e1dd2df1127171711711210df17713dcdf177bbf4f1df2540df2e4f7bcde4f19bdf2540dfdb41fd0f6bcd350001ffcde4fbb2540df540df0b0001ffcb3bd0f5b5b2a0001ffcd3ce4f1fb0001ff21d0f1e4f1181f110c0e0001ff1540df21eb1eb1b3dfeb110eeb117eb1be0001ff19d620001ff9d332df0e90e0b91f4df90e0b3d0001ff030001ff990e0b5d0001ffe20001ff91b4df90b0b903df272df303dfb52df003dfed0001ff9d620001ff9d232df0e969b40f9b993d0001ff420001ff73f9b9a9f95d0001ff020001ff17f9b99803df172df203dfa52dfff2dfed0001ff9d620001ff9d132df9696dfb55f0b0b99f0beb4df0e0bdb6dcaf55f1dcf7bf50001ff0e0b6d55f4d0001ff520001ff2ba0001ff7b060001ff0e0b6d55f6d0001ff120001ff1ee0001ff7bf10001ff0b0b6d55f703dfdbf62df103df952dfef2dfe42dff61df1330001ff1d32df211fb00b0b71f011fcf00b71f0813df501df301dfdf3df0b10101002020200e10102e1010700001ff2330001ff2c32df292fb00b0b71f022fcf00b71f0713dff11dff11df10bb00202020319df0b202a9f02201220202e20220330001ff1b32df211fb10b0bb6f0b11fcf10bb6f0b613dfcb0df9b0df2e1b6f4e1212b6f2e2db3df0b119cadf5e1210001ff1330001ff1932df24b3f0df09f110b0e1fb17b5f0df1d0001ff3f0df31cdf09f11f4df111f4df1f2f2a0001ff114e23e1b92df7e1f10001ff2330001ff2832df24bc11dff8f220b292fb27be11df3d0001ffc11df31cdff8f1e212bb6e2857df3a0001ff3e212592df6e2330001ff1732df24b7a0dff7f110b0e1fb17b9a0df9bf7a0dfcaff7f7e11e2115d0001ff121221e1e82df5e1 115))) (by decide +kernel)
def ZfP : List Zk := Zo Zg 256 10 [0x14041808d0100e,0x14a8041808b8100e,0x14041808b8100e,0x140419ec08100e,0x4189c08100e,0x142804186008100e,0x1404206008100e,0x1438046008100e,0x418449008100e,0x4189008100e,0x142804184408100e,0x1404204408100e,0x1438044408100e,0x167c041808100e,0x1470041808100e]
set_option maxHeartbeats 0 in
lemma ZmI : Ze Zh ZfP := capStep ZaU (Zn 362 515 0 (Zb Zj 754 (unW 0xb02dfbb4270dfec40ddc454f5b3d5b43c40d44511ef4e60df270df1b4ebec40ddc4c0001ff454fe60df29f270df14d10001ffec40ddc454faf0001ffb10001ff6c71477477476c76c71bb020020405b43c0d2f471f02014260001ff0471f0353df4b10df01010100104010171477477471717db281df802df2bb0ff0ffcfcf0f2b6b201df28f8b5b2bb0f2bfc2b1b3bfcfc2b201df201dfb0f2b31cdf2b2bfcfc5b5f8b2bb0f5fcfcf2f5d9d9af5a5f2b1b4dfb0f5fc9c2b6b5d79f52bd72df55db181df702dfd1f26f8a9fb0fb0f8b0f2d86b7f0dfd7faac0001ff81b26f5b80c887f0df7f0df826f3b5fa326f8b0fb0f1f5df5d9d9af3a326f8b0fab86b5d79f38c72df33481df8602df8bf0dffcb0f0e82b99f8abfbf0df81411b1b841b3b848bf0df3101effc880611eff9f170f812ffc108df88af1a0f870f877f682df4b600001ff502df4b31f33f233f2ff0df7b33fcf0001ff31fff0df2df0df133f1ff0df1bb212d0001ff133f1ff0df121a72df1159f1c81df2162b81133f0e1ff0df1222b8803f7e0001ff831cdf88224e1f2f2c0001ff5e1c92df6e1402df2bf3f080dfa6f07ff0f2babf3b0df9c9c5b2bf3f2b9c2b1b3b9c9c2b3b0dff3f2b45cdf2b2ba6f07f53a0001ffa5f2bf3f5a6f07f9c2b79f52b28f59c2b1b4df9c59c492df0e9c55302dfaba0df8a9ff3ff3f8f3f2d8abfca0dfabaab81bab5b80c88ca0df8ba0df33a0001ffa3ba0df8f3fab879f3828f3a3ab8f3fab392df0eab33202df8fa0dfa6ff3f0e82b99f8abffa0df81411b1b841b3b848eb4df07f88caf05f1e1fa6f86b0001ff1ea2df8786c6cdb31efdb31ef102df4b66f18f218f22b0df7b18ffd0001ff66f2b0df21b0df118f12b0df179f218b0001ff1eb1eb121092dfebeb11e81df11c8f2c8f84b2b8bb17b21e13b15b13c1822845cdf810dff33df845cdf8ce17171711210df1771f82df77117cf1df03b20ccd80df3b20cccc3b4bd80df901dfbb0a01df0cc03b3b5b5b4b0001ffd80df3c00603df003b10110100c01013b1901df1972df117010071df0e0cb0e010071f101071fb33df0e071f3b71f38f40e0df3df3b1e01010bf1df2dc20c0df0d0ddc21c0df0d0ddc67b0df0c0dfbb21c0dfec0dec3bdc5b5b8af7b0df3cec15af21dc10c0df1f9f113b2dfec121eb1eb11eb117eb11 106))) (by decide +kernel)
def ZfQ : List Zk := Zo Zg 256 10 [0x1488041808100e,0xbc041808100e,0xa8bc041808100e,0x14fc28041808100e,0x150828041808100e,0x1508041808100e,0x1504042008100e,0x14a8042008100e,0x1428042008100e,0x1450280408100e,0x140418083c102e,0x140418083c12]
set_option maxHeartbeats 0 in
lemma ZmJ : Ze Zh ZfQ := capStep ZaU (Zn 362 515 0 (Zb Zj 558 (unW 0x6422df251f2b2f6b2cb2f27c0dfcb51fdb2cb2f1eb21eb1eb1eb1763df2151f1b2f1b2f116222df00206b2c020cb06b2cb2f160101b2f160a7f0e010f2f01f0e10207c0df0cb051f0a0f2c263df2cb2f0a61df30f812df430f30f25f4c51df13f41b1b813feb4df0e1b25fe30001ffc51df430f30f4e0001ff46f90001ff41b1b88d2df25fc51df430f30fb53df462a0001ff41b83d582df433df6c0001ff712df2d4e41df13f41b1b4a9f30f5b1b5b41b41b41b4813f6c4df0e1b89f140001ffe41df2e0001ff465cf41b1b430f8ca0001ff89fe41dfab462cf41b430f83d482df333dfc52df6471df612df2d47b801df7ba41b1b4a9f38f5b438f41b471f4a801df2bf463a0001ff471f1b32c0001ffadf3df0e1b438f34b0001ff3aab4f90001ff341b438f3ee0001ff33512df2d4fb0dfa4b6f1b4a9f6b0df5b46b0df41b4b6f4afb0dfab42cfab4b6f1b39afaab4f9f34b6f1b46b0df3b9f3adb3df0e1b4ab3ab33c61df11bb4b3f211422485b43c4fc471f482471ffc853df4caf80e141143e142b2df1714142e1b61df4012df4e8f13f4413ffc447c0001ff1e499feb4df484caf79fa0f40cffc464a0f42cf8f0001fff02df4e8f13f4413fa6f448c0001ff1e499feb4df484caf05f440f42c0001ffa6ffa2df46c6ca7f1971df210201497f0400b471f014260001ff020471f0753df4c01df010df3df0b1040101410104041e107b871dfd02df20b297f0e0b2260001ff0b0b653dfc4f97f1bb210b197f12d0001ff1210b197f13f0001ff11c02dfbb07d0df00cc3b405b3d5b43c0cc499f3b5d0df01b4cc04cc3b3c0001ff44d0df0740001ff010cc00cc3b407d05d0df0147043b44d0df443dfe72df233df0 79))) (by decide +kernel)
set_option maxRecDepth 16384 in
def Zpe : List Zk := (((ZfJ ++ ZfK) ++ (ZfL ++ ZfM)) ++ ((ZfN ++ ZfO) ++ (ZfP ++ ZfQ)))
set_option maxRecDepth 16384 in
lemma Zpf : Ze Zh Zpe := (Za (Za (Za ZmC ZmD) (Za ZmE ZmF)) (Za (Za ZmG ZmH) (Za ZmI ZmJ)))
def Zpg : List Zk := Zo Zg 256 11 [0x14041808100c1d,0x14041808100c4a,0x14041808100c32,0x14041808102c0e,0x4180810240e,0x1404180864100e,0x1404186008100e,0x1404184408100e,0x1504041808100e,0x14a8041808100e,0x1428041808100e,0x14042008100e,0x14380408100e]
set_option maxHeartbeats 0 in
lemma Zph : Ze Zh Zpg := capStep Zpf (Zn 362 117 0 (Zb Zj 658 (unW 0x340001ff5b5b96f4d1b96f161df0e5b4d4d1b96fd7f161df5b5b4d4d1b4a0001ff160001ff96f161df5b323df5b4d1b4b0001ff450001ff28f9d420001fff5f1b5b2d6df1e5bf5fd41dff90001ff1bf5f260001ffd41dfe1f1b5b5b4a0001ff250001fff5fd41dffaf1b5b5b4b0001ff450001ff28f9d220001ffbb62fbafbaf62f4d1b62f88f5b65b30f3c88f4d30f58fdf1b62fbaf033df1b4d1bcbf30f037df88f62f360001ffbaf69bf6360001ff4d4d1b30f88f9bf350001ff62fbafeb28f6550001ff4d1b30f88f1b0001ffdb350001ff28ff90001ff6d7f920001ffbb17bb01df01f224d1b2d3f5b13cd3f4dd3f2dadf1b2b01dfe9f16b60001ff4d2dadf1bcbfd3fd3f1e9f2f62df1b4d1b1d3f1e1f12eb140f111b1d3f112f11830001ffbb12c0df22032df1b25b0df5b13ceb4d4d032df1b22c0dfeb1b60001ffeb4d032df1b2cf5b0df5b0df1a0f2eb140f11032df1b15b0df19b0001ff12f22df1beb1bb39df1eb1eb1164bfa20001ff2fc274f6bb0ffcbb16df0df59f240f11bfc5b13c74f2df0dfdf0df7bfc05fb0f58adf74f170f21fc174f362df6a0f70f121fc174feb16670f1105f11e20001ff2a6f27cf6bf3f7cfbb17b1b0dfeb2eb11beb5b13ceb21b0df7ba6f16ff3f037df7cf15d21a6f17cfeb1e1f11e1f121eb1eb05f0eeb1140f430001ff2830df269f4bc0f69f2830df7b10f4bc0f69fbb14b830dfeb2eb11beb5b13cebeb140feb143f2110f8a4df169f115f1830df21eb1ebeb1eb864df12feb164bf6540001ff4b90b7b0b4b9dd6b0b9dd15f860001ff6b0b9dd15f860001ff6b0b9ddbbfb50001ffba0001ff650001ffb5fe9f6740001ff53fcc0c0c6b0c0c53f83fcbcc40f0c0c53fa7f83f72fcc0c0c362df6a0f250001ffbb53f83f83fca0001ff01f1bcc5b5bdb0c3c0c53f83f4bcc0c0c15fb60001ff79fa20001ff66afebd90001ff664fa50001ffa20df0da20df04f7b460df04fa20df970dfdbcb0d7d460df04fa20df00f970df4b0d460df04f6b14feb970df7eb7eb7e9f0eeb530001ff7bba20df970df70c0001ff01f1b75b5b650001ff460df3c7aafe1f16f7ecf2d2f23c4b94f3c2d10df7bd2f4b94f3c1621d2f13c16171717172f7864dfc30001ffeb1bb1d10df740f11b75b13c72c0001ff13d7bbbb5bbb4b5b0cbbbb7b4d70f5b0cbb6bbb3fbb6b4d4d5b0c5d675fbbbb6b4d5b0ca0f070001ff40f7d14f0ebb6b4d5b0c70f01fdbdb 111))) (by decide +kernel)
def Zpi : List Zk := [([0, 1, 2, 3, 4, 5].map xN, 10, 2)]
set_option maxHeartbeats 0 in
lemma Zpj : Ze Zh Zpi := capStep Zph (Zn 362 13 0 (Zb Zj 34 (unW 0x59fbbbb5bbb4b5b0cbbbb7b4d7d5b0cbb41fbb4b4d5b0cdb41fbbbb4b4d5b0cdb01fdb6 5))) (by decide +kernel)
lemma Zpk : Ze Zh [([0, 1, 2, 3, 4, 5].map xN, 10, 2)] := Zpj

def T_raw : Nat := 16493347523594611951
def wit : Circuit := ⟨[⟨.not, [1]⟩, ⟨.or, [2,3]⟩, ⟨.or, [4,7]⟩, ⟨.or, [6,4]⟩, ⟨.and, [1,2]⟩, ⟨.or, [0,10]⟩, ⟨.and, [5,11]⟩, ⟨.and, [2,9]⟩, ⟨.or, [6,12]⟩, ⟨.and, [13,11]⟩, ⟨.and, [14,8]⟩, ⟨.not, [16]⟩, ⟨.or, [17,15]⟩], 18⟩
lemma wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
lemma wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := ZjC wit_legal (by decide +kernel)
lemma upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
lemma lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact Zdu (T := T_raw) (Tp := stop_T) (V := 13) (Lf := 10) (p0 := 0) (p1 := 4) (p2 := 5) (p3 := 39) (by decide +kernel) (by decide +kernel) stop_B (by change ZP true stop_R stop_T 10; exact stop_L) (by decide) Zpk h hlt

end PEqualNP.Outside.V_meta_127592__k13_aux

theorem PEqualNP.Outside.V_meta_127592__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16493347523594611951 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16493347523594611951 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127592__k13_aux.upper, PEqualNP.Outside.V_meta_127592__k13_aux.lower⟩
