import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127475__k13_aux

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
def ZbO (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
lemma ZX {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
lemma ZiC {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (ZbO d) b a := by
  rcases ZX h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, ZbO, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
lemma ZmX {u d} (h : allowed u d) : allowed u (ZbO d) ∧ ZbO (ZbO d) = d := by
  rcases ZX h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def ZT (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ ZT u target k (insert (bin d a b) U)
lemma ZT.stop {u} {target : Sig} (hp : proper target) : ZT u target 0 {target} := ⟨rfl, hp⟩
lemma ZT.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : ZT u target k (insert (bin d a b) U)) :
    ZT u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
lemma ZT.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), ZT u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (ZT.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : ZT u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (ZT.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : ZT u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma ZcQ {u target k S} (h : ZT u target k S) : ∀ a ∈ S, proper a := by
  induction h using ZT.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma ZmY {u target k S} (h : ZT u target k S) : S.card ≤ k + 1 := by
  induction h using ZT.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma Zaq (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma ZaA (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma Zai (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma Zas (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
lemma Zap {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
lemma Zbz (a : Sig) : nrm false a = a := rfl
lemma Zqn (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, Zai, Bool.not_true]
lemma ZmZ {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
lemma ZiD (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
lemma ZjC (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, Zai, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, ZiD]
lemma ZbS {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
lemma ZjW {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact ZbS h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
lemma ZaN (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
lemma Zna (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply Zap
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, ZaN, ha, hb, Zas, Zai, Bool.and_true, Bool.and_false,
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
def ZaF (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma ZiE (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Zap <;> intro i <;>
    simp only [Zas, Zaq, ZaA, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma Zoj : neg zero = one ∧ neg one = zero := by decide
private lemma Zcm {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma ZjD {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := ZiE a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := ZiE b
  by_cases he : a = b
  · subst b
    left
    rcases ZX hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases Zcm ha with rfl | rfl | ⟨ham, hap⟩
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
  rcases Zcm hb with rfl | rfl | ⟨hbm, hbp⟩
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
lemma ZcR (a : Sig) : nrm true a ≠ one := by
  intro h
  have := Zqn a
  rw [h, ZaA] at this
  exact Bool.noConfusion this
lemma ZgU {u w a b} (d : Bool) (ha : ZaF u w a) (hb : ZaF u w b) :
    ZaF u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := ZjD (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold ZaF
    simp only [Zbz] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := Zna d a b
    unfold ZaF
    rw [eq]
    exact ZjD e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨ZcR a, ZcR b⟩)
lemma ZaQ {u w} {v : Sig} (h : v = zero ∨ v = one) : ZaF u w v := by
  refine Or.inr fun hp => ?_
  have := ZjW hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma ZcD {u} (w : List Sig) (i : Nat) : ZaF u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact ZaQ (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
lemma Zok {w a} (h : ZaF true w a) : ZaF true w (neg a) := by
  unfold ZaF
  rwa [ZjC]
def ZK (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma Zol (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ZK g = false) :
    ZaF u (w.map (nrm u)) (gv w g) ∨ (ZK g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : ZaF u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply Zap
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, ZaN, ZaA, Bool.and_true]; simp only [ite_true, ZaN, Zaq, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (ZaQ (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (ZcD w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact ZgU d (ZcD w i) (ZcD w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact ZaQ (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, Zoj]))
    | cons i l => exact Zok (ZcD w i)
private lemma Znb {u target} {w : List Sig} {z : Sig} {k S c} (h : ZT u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ ZT u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := ZcQ h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : ZT u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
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
        exact ⟨_, _, Nat.le_refl _, ZT.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma Znc (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (Zaq _).symm
  | some a => rfl
private lemma Zqo (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, Znc]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact ZaA _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [ZaN]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact Zaq _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [ZaN]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [Zai, Zaq]
    | cons a l => exact Zai _ _
private lemma ZiF (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, Zqo i g w (hg g (List.mem_cons_self ..))]
abbrev Zv (R : Type) := R → Bool
def inv {R} (a : Zv R) : Zv R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Zv R) : Zv R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Zv R) : Zv R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Zz {R} (a : Zv R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Zv R) : Nat := by
  classical exact if Zz a then 1 else 0
noncomputable def mass {R} (xs : List (Zv R)) : Nat := (xs.map cost).sum
def Zo {R} (u : Bool) (pool : List (Zv R)) (v : Zv R) : Prop :=
  v ∈ pool ∨ Zz v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Zv R)) := ∀ a ∈ xs, Zo u pool a
def ZE {R} (u : Bool) (roots : List (Zv R)) : Nat → List (Zv R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Zv R)) (a b : Zv R), ZE u roots p bank ∧ Zo u bank a ∧
      Zo u bank b ∧ c = combine op a b :: bank
lemma ZE.start {R u} {roots : List (Zv R)} : ZE u roots 0 roots := rfl
lemma ZE.two {R u} {roots : List (Zv R)} {p bank a b} (op : Bool) (h : ZE u roots p bank)
    (ha : Zo u bank a) (hb : Zo u bank b) : ZE u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
lemma ZE.ind {R u} {roots : List (Zv R)} {motive : ∀ p bank, ZE u roots p bank → Prop}
    (start : motive 0 roots ZE.start)
    (two : ∀ {p bank a b} (op : Bool) (h : ZE u roots p bank) (ha : Zo u bank a)
      (hb : Zo u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (ZE.two op h ha hb))
    {p bank} (h : ZE u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Zv R) : Nat → List (Zv R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Zv R) (rest : List (Zv R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
lemma Run.stop {R u} {goal : Zv R} : Run u goal 0 [goal] := List.Perm.refl _
lemma Run.perm {R u} {goal : Zv R} {s : Nat} {xs zs : List (Zv R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
lemma Run.two {R u} {goal : Zv R} {s : Nat} {a b : Zv R} {rest : List (Zv R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
lemma Run.ind {R u} {goal : Zv R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
lemma Zbh {R} (a : Zv R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
lemma ZgV {R} (a : Zv R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
lemma Zav {R} {a : Zv R} (h : Zz a) : Zz (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
lemma ZaL {R} (a : Zv R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
lemma Zdc {R} (a : Zv R) : cost (inv a) = cost a := by
  have : Zz (inv a) ↔ Zz a := ⟨fun h => ZaL a ▸ Zav h, Zav⟩
  by_cases h : Zz a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Zz (inv a) from fun x => h (this.mp x), ite_false]
lemma ZaO {R u} {bank : List (Zv R)} {a} (hu : u = true) (h : Zo u bank a) : Zo u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (ZaL a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (Zav h))
  · exact Or.inl h
lemma ZhQ {R} {a b : Zv R} (op) (h : Zz a) (g : Zz b) : Zz (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
lemma ZhR {R u} (op) {a b : Zv R} {bank}
    (h : Zz a ∨ Zz b) (ha : Zo u bank a) (hb : Zo u bank b) : Zo u bank (combine op a b) := by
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
lemma ZaB {R u} {bank v} (w : Zv R) (h : Zo u bank v) : Zo u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
lemma ZjX {R u} (roots : List (Zv R)) {p bank a b} (op) (hp : ZE u roots p bank)
    (ha : Zo u bank a) (hb : Zo u bank b) :
    ∃ q next, ZE u roots q next ∧ Zo u next (combine op a b) ∧
      (∀ v, Zo u bank v → Zo u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Zz a ∨ Zz b
  · refine ⟨p, bank, hp, ZhR op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Zz a <;> by_cases cb : Zz b
    · simp only [cost, ca, cb, ZhQ op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Zz a := fun h => c (Or.inl h)
    have cb : ¬Zz b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, ZE.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => ZaB _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
lemma Zdq {R u} {bank : List (Zv R)} {d a b} (hd : allowed u d) (ha : Zo u bank a) (hb : Zo u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Zo u bank x ∧ Zo u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases ZX hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, ZaO hu hb, rfl, Zdc b⟩
  · exact ⟨false, inv a, b, rfl, ZaO hu ha, hb, Zdc a, rfl⟩
lemma ZcS {R u} (roots : List (Zv R)) {p bank a b} (d) (hd : allowed u d) (hp : ZE u roots p bank)
    (ha : Zo u bank a) (hb : Zo u bank b) :
    ∃ q next, ZE u roots q next ∧ Zo u next (comb d a b) ∧
      (∀ v, Zo u bank v → Zo u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := Zdq hd ha hb
  rw [e, ← cx, ← cy]
  exact ZjX roots op hp hx hy
lemma Zaw {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
lemma contraction {R u} {goal : Zv R} (nc : ¬Zz goal) {s ws}
    (h : Run u goal s ws) (roots : List (Zv R)) {p bank}
    (hp : ZE u roots p bank) (hs : supply u bank ws) :
    ∃ q next, ZE u roots q next ∧ Zo u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := ZcS roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases Zaw hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Zaw hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := ZgV a (kept kb b rest) ka
    have hlen' := ZgV b rest kb
    rw [Zbh] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [Zbh, Zbh]
    omega
def observe (a : Sig) : Zv Row := fun r => bit r a
def table (f : Zv Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
lemma Zax (f : Zv Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
lemma Zbk (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact Zax (observe v) ⟨j, hj⟩
lemma ZhS (f : Zv Row) : observe (table f) = f := by funext r; exact Zax f r
lemma ZjE (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact Zai _ _
lemma ZfT (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, Zas, comb]; split_ifs <;> rfl
lemma ZbT {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
lemma ZaC {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
lemma ZaM (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma ZaG (a b : Sig) (U : Finset Sig) :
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
lemma Zom {u} {T : Sig} {k S} (h : ZT u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using ZT.ind generalizing v with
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
    have bm := ZaC kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := ZaC ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [ZaM, ZaM, er]
      exact ZaG a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, ZbT, ZbT, ZfT] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
lemma Znd (f : Zv Row) : table (inv f) = neg (table f) := by
  rw [← Zbk (neg (table f)), ZjE, ZhS]
lemma Zjr (d : Bool) (f g : Zv Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply Zap; intro r; rw [Zax, ZaN, Zax, Zax]; cases d <;> rfl
lemma Zbl {u} {bank : List (Zv Row)} {a} (h : Zo u bank a) :
    ZaF u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply ZaQ
    cases b
    · exact Or.inl (Zap fun i => (Zax _ i).trans (Zaq i).symm)
    · exact Or.inr (Zap fun i => (Zax _ i).trans (ZaA i).symm)
  · have := Znd a
    refine Or.inl ?_
    rw [← ZjC, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
lemma ZfU {u} {roots : List (Zv Row)} {p bank}
    (h : ZE u roots p bank) {T k S} (run : ZT u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ ZT u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using ZE.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, Zjr] at sub
    have rep := ZgU d (Zbl ha) (Zbl hb)
    obtain ⟨k', S', hk, run', sub'⟩ := Znb (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def Zae (a : Sig) : Bool := !(bit 0 a)
lemma Zqp {u} {w : List Sig} (h : w.all Zae = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact ZmZ (by have hw := List.all_eq_true.mp h a ha; simp only [Zae, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
lemma ZjY {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : Zae T = true) (nR : roots.all Zae = true)
    (h : ZE u (roots.map observe) p bank) (hit : Zo u bank (observe T)) :
    ∃ k S, k ≤ p ∧ ZT u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := Zbl hit
  rw [Zbk] at hm
  unfold ZaF at hm
  rw [ZmZ (by simp only [Zae, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := ZfU h (ZT.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, Zbk, List.map_id']
  rw [e, Zqp nR] at hs
  exact hs
lemma ZaW {u T k S} (h : ZT u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using ZT.ind with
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
lemma ZiG {u T k S} (h : ZT u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := ZaW h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
lemma Zco {u T k S} (h : ZT u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using ZT.ind with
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
def ZpB (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, ZE u (roots.map observe) p bank → Zo u bank (observe T) → L ≤ p
def ZA (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬ZT u T k S
def Zcq (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
lemma Zdd {u roots T L} (hp : proper T) (nT : Zae T = true) (nR : roots.all Zae = true)
    (essential : ∀ a ∈ roots, Zcq T roots a)
    (noRun : ZA u T L roots.toFinset) : ZpB u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := ZjY hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact ZiG run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
lemma ZaX {v : Sig} (hv : proper v) : ¬Zz (observe v) := by
  rintro ⟨b, h⟩
  have hr : ZaF false [] v := by
    apply ZaQ
    cases b
    · exact Or.inl (Zap fun i => (congrFun h i).trans (Zaq i).symm)
    · exact Or.inr (Zap fun i => (congrFun h i).trans (ZaA i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
lemma Zne (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
lemma ZjZ (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def Zcr (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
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
lemma ZB (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
lemma ZQ (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
lemma Zal (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
lemma ZaR (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
lemma nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
lemma ZaH (w p : Nat) : Zcr w (Nat.pow 2 p) = w.testBit p := by
  unfold Zcr
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [ZQ, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [ZQ, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
lemma ZfV (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply Zap; intro r; rw [Zas, ZB, ZB, ZB]
  by_cases h0 : o = 0
  · subst h0; exact ZQ a b _
  by_cases h1 : o = 1
  · subst h1; exact Zal a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [ZaR, ZQ]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [ZaR, ZQ]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
lemma Zon (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
lemma Znf : W full = one := by
  apply Zap; intro r; rw [ZB, ZaA]; revert r; decide +kernel
lemma ZcE {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def Zag (R : List Nat) : List Sig := R.map fun i => W (xN i)
def ZP (u : Bool) (R : List Nat) (T L : Nat) : Prop := ZpB u (Zag R) (W T) L
def Zw (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (Zag R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev Zwh (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ Zae (W T) = true ∧ (Zag R).Nodup ∧ (Zag R).all Zae = true ∧
  (∀ a ∈ Zag R, Zcq (W T) (Zag R) a) ∧ proper (W T)
lemma ZbA {T R E} (h : Zw T R E = true) : Zwh T R := by
  simp only [Zw, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ Zag R, Zcq (W T) (Zag R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [ZB, ZB]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [ZB, ZB]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (ZB 0 T).trans h0; simp only [Zae, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (ZB 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [Zae, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, Zaq, Zaq] at hd; exact hd rfl
      · intro hh; rw [hh, ZaA, ZaA] at hd; exact hd rfl
lemma Zwi {u T R E K} (hB : Zw T R E = true) (h : ZA u (W T) K (Zag R).toFinset) :
    ZP u R T (K + 1) := by
  have b := ZbA hB
  exact Zdd b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
lemma Zbo : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def Zaj (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
lemma Zbi {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
lemma Zng {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (Zaj ws a b d ka kb).length ≤ cap →
      ZA u T (cap - 1) (Zaj ws a b d ka kb).toFinset) :
    ZA u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using ZT.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := ZcQ tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, Zbi (hn.erase _) b, Zbi hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [ZaM, ZaM, er, he, her]
      exact ZaG a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := ZaC kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (Zaj ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, ZaC ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (Zaj ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := ZmY tail
    have len : (Zaj ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def ZbU (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def Zab (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def ZS (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def Zaa (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
lemma ZbV (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((Zaa rest a b z ka kb).map W).toFinset = (Zab rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [Zaa, Zab, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
lemma Zdr (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (Zaa rest a b z ka kb).length = (Zab rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [Zaa, Zab, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
lemma Zka {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ Zaa rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [Zaa, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
lemma ZgW {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (Zab rest a b z ka kb).Nodup) :
    ((Zaa rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((Zaa rest a b z ka kb).map W).toFinset.card = (Zab rest a b z ka kb).length := by
    rw [ZbV, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, Zdr]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
lemma Zbu : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (Zbu h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
lemma ZiH {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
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
lemma ZgX {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := ZiH h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => ZcE (h2 x hx) (h2 y hy) e⟩
def Zr (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, ZA u (W T) k (s.map W).toFinset
lemma Zs (u T k) : Zr u T k [] := fun _ h => by cases h
lemma Zcn {u T k D1 D2} (h1 : Zr u T k D1) (h2 : Zr u T k D2) : Zr u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma Zat {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || ZS z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || ZS z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact Znf))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
lemma Zt {u R T E K W'} (hB : Zw T R E = true) (hI : Zr u T K W')
    (h : W'.contains (R.map xN) = true) : ZP u R T (K + 1) := by
  apply Zwi hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [Zag, List.map_map, Function.comp_def] using this
def Zm {R S : Type} (rows : S → R) (a : Zv R) : Zv S := fun r => a (rows r)
lemma ZhT {R S : Type} (rows : S → R) (k : Bool) (a : Zv R) (ws) :
    (kept k a ws).map (Zm rows) = kept k (Zm rows a) (ws.map (Zm rows)) := by cases k <;> rfl
lemma Zbm {R S : Type} (rows : S → R) (d) (a b : Zv R) :
    Zm rows (comb d a b) = comb d (Zm rows a) (Zm rows b) := by unfold comb; split_ifs <;> rfl
lemma ZiI {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (Zm rows goal) s (ws.map (Zm rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, ZhT, Zbm] at ih ⊢; exact Run.two op hd ka kb ih
lemma Zds {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Zz (Zm rows goal)) {roots : List (Zv S)} {p bank L}
    (hp : ZE u roots p bank) (hs : supply u bank (ws.map (Zm rows)))
    (hl : ∀ q bs, ZE u roots q bs → Zo u bs (Zm rows goal) → L ≤ q) :
    L + mass (ws.map (Zm rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (ZiI rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev ZD := Nat × Nat × List Nat × Bool
def Zc (u : Bool) (R : List Nat) (T : Nat) (s : ZD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ Zag R, Zo u (roots.map observe) (Zm f (observe a))) ∧
    ¬Zz (Zm f (observe (W T))) ∧
    ∀ p bank, ZE u (roots.map observe) p bank → Zo u bank (Zm f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def Zdt : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && Zdt xs
lemma Znh {l : List Nat} (h : Zdt l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [Zdt, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def Zbp : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => Zbp vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
lemma ZbW (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
lemma Zoo (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    Zbp vs w r < 64 := by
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
lemma Zbv (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (Zbp vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [Zbp, ih _ _ hni, Zal, ZbW, decide_eq_false hne, Bool.and_false, Bool.or_false]
lemma ZiJ (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (Zbp vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [Zbp, List.getElem_cons_zero]
      rw [Zbv vs _ _ v hv_not, Zal, ZbW, hw v (List.mem_cons_self ..), ZjZ, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [Zbp, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [Zal, ZbW, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def ZiK (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  Zdt vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := Zbp vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
lemma Zn {u R T E R' E' G d L vs w flip} (_hB : Zw T R E = true) (hB' : Zw G R' E' = true)
    (hL : ZP u R' G L) (h : ZiK u R T R' G d vs w flip = true) : Zc u R T (d, L, vs, flip) := by
  have b' := ZbA hB'
  simp only [ZiK, Zne, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := Znh hnd
  let f : Row → Row := fun r => ⟨Zbp vs w r.val, Zoo vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := ZB _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ Zag R, Zo u ((Zag R').map observe) (Zm f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : Zm f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, ZB, Zbo ⟨vs[j], hi6⟩ (f r), Zbo ⟨j, hj6⟩ r]
        exact ZiJ vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : Zm f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, Zbo ⟨i, hi6⟩ (f r)]
        exact Zbv vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, Zag R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : Zm f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, ZB]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact ZaX b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : Zm f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, ZB]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => ZaX b'.2.2.2.2.2 (by rw [← ZaL (observe (W G))]; exact Zav hc)
  · cases flip
    · have obs : Zm f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, ZB]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : Zm f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, ZB]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := ZaO hu ha
      rw [ZaL] at ha'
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
def ZiL (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => ZiL u (bif ZbU u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def ZiM (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Zv Row := Zm f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Zv Row)) (P : List Nat) : Prop := ∀ v ∈ P, Zo u bank (RF f v)
lemma Zbw (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := ZB _ _
lemma ZfW {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [ZB] at h; rw [Zbw, Zbw]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
lemma ZfX {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [Zbw]; exact Nat.zero_testBit _
lemma Zni {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
lemma ZtI {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [ZB] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [Zbw, Zbw]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
lemma Zkb {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Zz (RF f v) := by
      rw [← ZfW dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, ZfX]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, Zni dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
lemma Zwj {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Zo u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← ZfW dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, ZfX]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, Zni dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, ZtI dom] at e
    have e' := ZaO hu e; rwa [ZaL] at e'
lemma Znj {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : ZbU u o = true) (hr : ZE u roots p bank) (hP : PS u f bank P)
    (ha : Zo u bank (RF f a)) (hb : Zo u bank (RF f b)) :
    ∃ next, ZE u roots (p + 1) next ∧ PS u f next P ∧ Zo u next (RF f (nb o a b)) ∧ ∀ v, Zo u bank v → Zo u next v := by
  obtain ⟨e, he, heq⟩ := Zon u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [ZfV, heq, ZfT, Zbm]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := Zdq (d := e) he ha hb
  refine ⟨_, ZE.two op hr hx hy, fun v hv => ZaB _ (hP v hv), ?_, fun v hv => ZaB _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
lemma ZjF {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Zo u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, ZfX⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
lemma Znk {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : ZE u roots p bank)
    (hP : PS u f bank P) : ∃ next, ZE u roots (p + cs.length) next ∧ PS u f next (ZiL u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, ZE u roots (p + 1) next ∧ PS u f next (bif ZbU u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : ZbU u c.1
      · refine ⟨_, ZE.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => ZaB _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := Znj c.1 _ _ ho hr hP (ZjF hP c.2.1) (ZjF hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev Zaf := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def ZaD (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then ZaD u d P vs (Nat.add acc 1)
    else if avD u d P m then ZaD u d P vs acc
    else none
def ZbB (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def ZfY (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : Zaf) : Bool :=
  match ZaD u c.1 c.2.2.2 rest 0 with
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
lemma Zbx {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Zo u bank (RF f v) :=
  Zwj dom hP (by simpa only [av, avD] using h)
lemma Zbq {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), ZaD u d P l acc = some s0 →
      (∀ v ∈ l, Zo u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [ZaD, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold ZaD at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := Zbq dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact Zbx dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := Zbq dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Zbx dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
lemma ZjG {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, Zbh]; exact Nat.add_le_add (Zkb dom v) ih
lemma ZgY {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Zv Row)) :
    ZbB d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [ZbB, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (Zkb dom a) _
lemma ZjH (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((Zab rest a b z ka kb).map observe).map (Zm f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [Zab, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def ZbX (u : Bool) (_R : List Nat) (T : Nat) (c : Zaf) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Zv Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Zz (Zm f (observe (W T))) ∧ ZE u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, ZE u (roots.map observe) p bank → Zo u bank (Zm f (observe (W T))) → c.2.1 ≤ p
lemma Znl {u R T c k rest a b o ka kb} (hc : ZbX u R T c) (ho : ZbU u o = true)
    (nd : (Zab rest a b (nb o a b) ka kb).Nodup)
    (h : ZfY u k rest a b (nb o a b) ka kb c = true) :
    ZA u (W T) k (Zab rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold ZfY at h
  cases hr0 : ZaD u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := Zbq dom hP rest 0 s0 hr0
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
        (sumc c.1 rest + cn c.1 (nb o a b)) + (ZbB c.1 ka a + ZbB c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = ZbB c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = ZbB c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', ZE u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Zo u bank' (RF f (nb o a b)) ∧
        (∀ v, Zo u bank v → Zo u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (ZbB c.1 ka a + ZbB c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := Znj o a b ho hr hP (Zbx dom hP ha') (Zbx dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, Zbx dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((Zab rest a b (nb o a b) ka kb).map observe).map (Zm f)) := by
      rw [ZjH]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Zo u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact Zbx dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact Zbx dom r2 (hka rfl)
        · exact kb' v hv
    have bound := Zds f (Zom run _ nd rfl) nc r1 supp lo
    rw [ZjH, Zbh] at bound
    have m1 := ZgY dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := ZgY dom kb b (rest.map (RF f))
    have m3 := ZjG dom rest
    have m4 := Zkb dom (nb o a b)
    omega
def ZL (u : Bool) (Z : List ZD) (c : Nat × List (Nat × Nat × Nat)) : Zaf :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, ZiL u (ZiM s.1 s.2.2.1) c.2)
lemma Zu {u R T} {Z : List ZD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, Zc u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (ZL u Z), ZbX u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (ZiM (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [ZfW dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := Znk q.2 (ZE.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [ZL, Nat.zero_add] using b1, b2, lo⟩
def Zbb (_l : List Nat) (v : Nat) : Nat := v
lemma Znm : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (Zbb l a) = W (Zbb l b) → W a = W b := by
  intro l hl a b h
  exact h
def ZhU (_T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && l.isEmpty
lemma Zkc {u T k} (l : List Nat) (hT : ZhU T l = true) (s : List Nat)
    (h : ZA u (W T) k ((s.map (Zbb l)).map W).toFinset) : ZA u (W T) k (s.map W).toFinset := by
  rw [show (s.map (Zbb l)) = s from List.map_id s] at h
  exact h
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Empty
abbrev KwM := Empty
def Zy (q : KwD) : KwM := q
def Zkd (_T : Nat) (_q : KwD) : Bool := false
def Znn (_l : List Nat) (_q : KwM) : Bool := false
lemma Zop {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : Zkd T q = true) (h : Znn l (Zy q) = true) : ZA false (W T) k (l.map W).toFinset := by
  cases q
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
lemma Zcp (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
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
lemma ZfZ (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := Zcp (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
lemma Zbc {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
lemma ZaI (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := ZfZ b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
lemma ZcT {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
lemma ZiN {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [ZQ, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
lemma ZcU {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← ZiN hv]
  rw [ZaI, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
lemma ZaY {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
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
def ZU (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (ZU N m) (Nat.pow 2 N))
lemma Zcs (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (ZU N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [ZU, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := Zcs N m x hx
    change x * (1 + ZU N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (ZU N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * ZU N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + ZU N m * x * 2 ^ N < 2 ^ N + ZU N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = ZU N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * ZU N m + 1) * 2 ^ N := by rw [Nat.mul_comm (ZU N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
lemma Zct (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (ZU N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (ZU N (m + 1)) = 2 ^ N * Nat.mul x (ZU N m) + x := by
      change x * (1 + ZU N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (ZU N m)]
      rw [Nat.mul_comm (ZU N m) x, Nat.mul_comm (x * ZU N m) (2 ^ N)]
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
      exact Zct N m x hx i' j (by omega) hj
def Zah (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif Zcr w m then blkM else 0) (Nat.mul (Zah blkM pow2N w ms) pow2N)
lemma ZiO (N w : Nat) : ∀ P : List Nat,
    Zah (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, Zah, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := ZiO N w ps
    simp only [List.map_cons, Zah, List.length_cons, Nat.succ_mul, ZaH]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change Zah (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
lemma ZiP (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (Zah (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, Zah, Zal, ZaH]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (Zah (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (Zah (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show Zah (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          Zah (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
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
      change (Zah (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show Zah (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        Zah (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact ZiP N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def ZO (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif Zcr w m then 1 else 0) (Nat.mul (ZO w ms) 2)
lemma ZbN (w : Nat) : ∀ Q : List Nat, ZO w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, ZO, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := ZbN w qs
    simp only [List.map_cons, ZO, List.length_cons, Nat.pow_succ, ZaH]
    change ((bif w.testBit q then 1 else 0) ||| (ZO w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
lemma ZcV (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (ZO w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, ZO, Zal, ZaH]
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
      exact ZcV w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
lemma Zga {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    ZA uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := ZaY hlt hne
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
  · obtain ⟨v, hv, hvp, hvq⟩ := Zco run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [ZB]; exact hpi.2) (by rw [ZB]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [ZB] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := ZaW run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [ZB, ZB, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [ZB, ZB]; exact hw0 x hx
def ZbY : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: ZbY 15 [x] xs
  | n + 1, acc, x :: xs => ZbY n (x :: acc) xs
def Zf (l : List α) : List (List α) := ZbY 16 [] l
lemma Zno {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ ZbY k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold ZbY at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold ZbY at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold ZbY at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
lemma Znp {l b : List α} {x : α} (hb : b ∈ Zf l) (hx : x ∈ b) : x ∈ l := by
  rcases Zno hb hx with h | h
  · cases h
  · exact h
def Zbr (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
lemma Zcu {l : List α} {i : Nat} {x : α} (h : Zbr (Zf l) i = some x) : x ∈ l := by
  unfold Zbr at h
  cases hb : nth (Zf l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact Znp (Zbu hb) (Zbu h)
abbrev ZI := List Zaf × List KwD × List (List Nat) × List Nat × List Nat
def ZI.cuts (t : ZI) : List Zaf := t.1
def ZI.kws (t : ZI) : List KwD := t.2.1
def ZI.perms (t : ZI) : List (List Nat) := t.2.2.1
def ZI.mts (t : ZI) : List Nat := t.2.2.2.1
def ZI.xts (t : ZI) : List Nat := t.2.2.2.2
def Zdu (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List Zaf)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match Zbr cuts i with
    | some c => ZfY u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match Zbr kwms (Nat.sub i n0) with
      | some q => Znn (Zaa rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), Zbr nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := Zaa rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => ZS w s) else kd.all (fun w => ZS (Zbb l w) s))
    | _, _ => false
def ZR : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match ZR ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def Zbs (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List Zaf)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if Zdu u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def ZY (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List Zaf)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match Zbs u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match Zbs u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match Zbs u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  Zbs u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def Zay (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List Zaf)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || ZS z0 s then some hs
      else ZY true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || ZS z1 s then some hs1
      else ZY true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || ZS z2 s then some hs2
      else ZY true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || ZS z3 s then some hs3
    else ZY true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || ZS z0 s then some hs
      else ZY false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || ZS z1 s then some hs1
    else ZY false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def Zde (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List Zaf)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match Zay u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => Zde u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def Zgb (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List Zaf)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match Zde u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => Zgb u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def ZtJ (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := Zah blkM pow2N w PM
  let vw := Nat.mul (ZO w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def Zke (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List Zaf)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(ZS T s)) then none
  else
    let winfo := s.map (ZtJ u blkM pow2N repM allM PM QM)
    Zgb u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (ZR winfo) 0 hs
def ZbC (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List Zaf)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match Zke u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => ZbC u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev ZG (u : Bool) (R : List Nat) (T : Nat) (t : ZI) : Prop :=
  (∀ c ∈ t.cuts, ZbX u R T c) ∧ t.kws.all (Zkd T) = true ∧ t.perms.all (ZhU T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def Zdv (T : Nat) (t : ZI) : Bool :=
  t.kws.all (Zkd T) && t.perms.all (ZhU T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
lemma ZC {u R T t} (hc : ∀ c ∈ t.cuts, ZbX u R T c) (h : Zdv T t = true) : ZG u R T t := by
  simp only [Zdv, Zne, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
lemma Zkf {u R T t k next o rest a b ja jb i} (ht : ZG u R T t)
    (hn : ∀ s ∈ next, ZA u (W T) k (s.map W).toFinset)
    (ho4 : ZbU u o = true) (nk : (Zab rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ Zaa rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : Zdu u k t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zy)) t.perms (Zf next) rest a b (nb o a b) ja jb i = true) :
    ZA u (W T) k (Zab rest a b (nb o a b) ja jb).toFinset := by
  unfold Zdu at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : Zbr (Zf next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ Zaa rest a b (nb o a b) ja jb, ZS (Zbb l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (Zbu hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [ZhU, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← ZbV]
          apply Zkc l hsym
          have hsub : (((Zaa rest a b (nb o a b) ja jb).map (Zbb l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((Zaa rest a b (nb o a b) ja jb).map (Zbb l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (Zbb l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, Znm l hlt5 he⟩
            exact hgen _ (ZgW nk)
          have hcard : (s.map W).toFinset.card ≤ (((Zaa rest a b (nb o a b) ja jb).map (Zbb l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (Zcu hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : Zbr (Zf (t.kws.map Zy)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← ZbV]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (Zcu hg)
          have hqok : Zkd T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (Zaa rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [Zdr]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [Zab, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact Zop (ZgW nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : Zbr (Zf t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact Znl (ht.1 q (Zcu hg)) ho4 nk hi
def ZaS (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def ZJ (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
lemma Zdw (u : Bool) (P Q : List Nat) : ZJ u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
lemma ZV {u P Q m1 m2 l1 l2} (h1 : ZJ u P Q m1 l1) (h2 : ZJ u P Q m2 l2) :
    ZJ u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [Zal, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
lemma Zaz {u P Q x} (hx : ZaS u P Q x) : ZJ u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
lemma Zqq (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (ZO w (Q.map (Nat.pow 2))) (ZU Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    ZaS u P Q (w, Zah (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (Zah (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (Zah (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := Zah (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (ZO w (Q.map (Nat.pow 2))) (ZU N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := ZiO N w P
  have hvw : vw < 2 ^ (M * N) := Zcs N M (ZO w (Q.map (Nat.pow 2))) (ZbN w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact ZcT
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := ZiP N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [Zct N M (ZO w (Q.map (Nat.pow 2))) (ZbN w Q) i j hi hj, ZcV w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, ZcU hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, ZQ, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, ZaR, etu, etv']
    simp only [↓reduceIte]
lemma ZgZ (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, ZaS u P Q x) →
    ZJ u P Q ((ZR ws).headD 0) (ws.map Prod.fst)
  | [], _ => Zdw u P Q
  | x :: xs, hxs => by
    have ih := ZgZ u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := Zaz (hxs x (List.mem_cons_self ..))
    unfold ZR
    cases hs : ZR xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [Zal, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact ZV hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using ZV hx ih
lemma Zdx {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    ZJ u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
lemma Zdy {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    ZJ u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ ZcT
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [ZQ, ZcU hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [ZaR, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
lemma Zau (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (Zab rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [Zab, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
lemma ZbZ {u : Bool} {R : List Nat} {T0 : Nat} {t : ZI} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : ZG u R T0 t) (hn : ∀ sx ∈ next, ZA u (W T0) k (sx.map W).toFinset)
    (ho4 : ZbU u o = true) (nk : (Zab (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ Zaa (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : ZJ u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (Zab (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : Zbs u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zy)) t.perms (Zf next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    ZA u (W T0) k (Zab (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold Zbs at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : Zdu u k t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zy)) t.perms (Zf next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact Zkf ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact Zga ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
lemma ZiQ {u : Bool} {R : List Nat} {T0 : Nat} {t : ZI} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : ZG u R T0 t) (hn : ∀ sx ∈ next, ZA u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : ZJ u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : ZJ u t.mts t.xts kaM [a]) (hkb : ZJ u t.mts t.xts kbM [b])
    (hkz : ZJ u t.mts t.xts kz [nb o a b])
    (hchk : ZY u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zy)) t.perms (Zf next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    ZA u (W T0) k (Zab (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : ZbU u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [ZbU, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (Zab (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := ZaC jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, ZaC ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases Zaw hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases Zaw h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ Zaa (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases Zka hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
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
  set kwms := Zf (t.kws.map Zy)
  set nx := Zf next
  set m0 := Nat.lor kRest kz
  cases h1 : Zbs u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : Zbs u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : Zbs u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact ZbZ ht hn opk nk sub rlen_eq hfit (ZV hkR hkz) (Zau (prefWs ++ bsWs) a b z false false) hchk
        · exact ZbZ ht hn opk nk sub rlen_eq hfit (by have h := ZV (ZV hkR hkz) hkb; rwa [List.append_assoc] at h) (Zau (prefWs ++ bsWs) a b z false true) h3
        · exact ZbZ ht hn opk nk sub rlen_eq hfit (by have h := ZV (ZV hkR hkz) hka; rwa [List.append_assoc] at h) (Zau (prefWs ++ bsWs) a b z true false) h2
        · exact ZbZ ht hn opk nk sub rlen_eq hfit (by have h := ZV (ZV hkR hkz) (ZV hka hkb); rwa [List.append_assoc] at h) (Zau (prefWs ++ bsWs) a b z true true) h1
lemma Zjs {u : Bool} {R : List Nat} {T : Nat} {t : ZI} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : ZG u R T t) (hn : ∀ sx ∈ next, ZA u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : ZaS u t.mts t.xts (a, ua, va, kaM)) (hb : ZaS u t.mts t.xts (b, ub, vb, kbM))
    (hkR : ZJ u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : Zay u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zy)) t.perms (Zf next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    ZA u (W T) k (Zab (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    ZiQ ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (Zaz ha) (Zaz hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold Zay at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZS (Nat.land a b) s then some hs
        else ZY false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zy)) t.perms (Zf next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := Zat hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZS (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := Zdx (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [ZQ, ZQ, Zal, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [ZQ, ZQ]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := Zat hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZS (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := Zdx (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [ZQ, Zal, ZQ, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [Zal, Zal]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZS (Nat.land a b) s then some hs
        else ZY true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zy)) t.perms (Zf next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZS (Nat.lor a b) s then some hs1
          else ZY true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zy)) t.perms (Zf next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || ZS (Nat.xor a (Nat.land a b)) s then some hs2
            else ZY true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zy)) t.perms (Zf next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := Zat hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZS (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := Zdy (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [ZQ, ZQ]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := Zat hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZS (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := Zdy (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [Zal, Zal]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := Zat hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || ZS (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := Zdy (u := true) (z := nb 2 a b) (@Zbc ua ub _ ha.1) (@Zbc va vb _ ha.2.1) (fun i j hi hj => by
              rw [ZaI, ZaI, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [ZaR, ZQ, ZaR, ZQ]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := Zat hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || ZS (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := Zdy (u := true) (z := nb 3 a b) (@Zbc ub ua _ hb.1) (@Zbc vb va _ hb.2.1) (fun i j hi hj => by
              rw [ZaI, ZaI, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [ZaR, ZQ, ZaR, ZQ]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
lemma ZjI {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List Zaf)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, ZaS u P Q x) → ZJ u P Q prefK prefWs →
    Zde u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (ZR ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      ZJ u P Q kRest (pW ++ bW) ∧
      Zay u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : ZaS u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, ZaS u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := ZgZ u P Q tl htl
      unfold Zde at hgo
      cases hst : ZR tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), ZR l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold ZR; cases ZR tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : ZR (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold ZR; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : ZJ u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := ZV hkP hsf_cov
        cases hpk_eq : Zay u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : ZJ u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := ZV (Zaz hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : Zde u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (ZR tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
lemma Zqr {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List Zaf)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, ZaS u P Q x) → ZJ u P Q prefK prefWs →
    Zgb u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (ZR ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        ZJ u P Q kRest (pW ++ bW) ∧
        Zay u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        ZJ u P Q kRest (pW ++ bW) ∧
        Zay u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : ZaS u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, ZaS u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold Zgb at hgo
      cases hst : ZR tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), ZR l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold ZR; cases ZR tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : ZR (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold ZR; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : Zde u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : Zde u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (ZR tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ZjI tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ZjI tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : ZJ u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := ZV (Zaz hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : Zgb u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (ZR tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
lemma ZtK {u R T E t k next s hs hs_out} (hB : Zw T R E = true) (ht : ZG u R T t)
    (hn : ∀ sx ∈ next, ZA u (W T) k (sx.map W).toFinset)
    (h : Zke u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZU t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (Zf t.cuts) (Zf (t.kws.map Zy)) t.perms (Zf next) s hs = some hs_out) :
    ZA u (W T) (k + 1) (s.map W).toFinset := by
  have b := ZbA hB
  unfold Zke at h
  dsimp only at h
  cases hpre : asc s && !(ZS T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := ZgX ha
    have lt := (ZiH ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := ZcE (lt x hx) b.1 e; subst this
      have : ZS x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (ZtJ u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (ZU t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, ZaS u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact Zqq u t.mts t.xts (lt w hw)
    apply Zng ndW hTm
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
    have hgo' : Zgb u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zy)) t.perms (Zf next)
        s [] winfo s (ZR winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := Zqr winfo s [] 0 hs hs_out hfst.symm hwinfo (Zdw u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        ZaS u t.mts t.xts (p1, u1, v1, k1) → ZaS u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        ZJ u t.mts t.xts kRest (pW ++ bW) →
        Zay u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zf t.cuts) (Zf (t.kws.map Zy)) t.perms (Zf next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        ZA u (W T) k (Zab (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact Zjs ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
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
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (ZfV d a c) fits
      have e : (Zaj (s.map W) (W a) (W c) d ka kb).toFinset = (Zab (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold Zaj Zab; rw [ZfV]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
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
      have hfl := ZmX hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [ZfV]; exact (ZiC hd _ _).symm) fits
      have e : (Zaj (s.map W) (W a) (W c) d ka kb).toFinset = (Zab (pW ++ bW) c a (nb (ZbO d) c a) kb ka).toFinset := by
        unfold Zaj Zab; rw [ZfV, ZiC hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
lemma Zcv {u R T E t k next} (hB : Zw T R E = true) (ht : ZG u R T t)
    (hn : ∀ sx ∈ next, ZA u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    ZbC u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZU t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (Zf t.cuts) (Zf (t.kws.map Zy)) t.perms (Zf next) Ws hs = true →
    Zr u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold ZbC at hl
    cases h1 : Zke u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZU t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (Zf t.cuts) (Zf (t.kws.map Zy)) t.perms (Zf next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact ZtK hB ht hn h1
      · exact Zcv hB ht hn ss hs' hl st hst
def Znq (t : ZI) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (ZU t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def ZH (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : ZI)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List Zaf)) (kwms : List (List KwM)) : Prop :=
  Zw T R E = true ∧ ZG u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = ZU t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = Zf t.cuts ∧ kwms = Zf (t.kws.map Zy)
lemma Zx {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : Zw T R E = true) (ht : ZG u R T t)
    (hc : Znq t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    ZH u R T E t n0 n1 blkM M N pow2N repM allM PM QM (Zf t.cuts) (Zf (t.kws.map Zy)) := by
  simp only [Znq, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
lemma Zj {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : ZH u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : Zr u T k next) (hnl : nl = next.length) (hnx : nx = Zf next)
    (h : ZbC u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    Zr u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact Zcv hB ht hI Wpart hs h
def Zdz (cs : List (List Nat)) (i : Nat) : Nat :=
  match Zbr cs i with | some v => v | none => 0
def ZiR : List Nat → List Nat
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
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: ZiR ws
def Zgc (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => Zgc v n (v :: acc)
def Zbt (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := Zdz pal b
      Zbt pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := Zdz pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        Zbt pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            Zbt pal prev n rest2 (Zgc prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else Zbt pal prev n rest (Zgc prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := Zdz pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            Zbt pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            Zbt pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            Zbt pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            Zbt pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def Zb (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  Zbt pal 0 tokens (ZiR ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def ZW : List Sig := Zag [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (ZW.getD i.val zero)
lemma Zqs : List.ofFn (fun i : Fin 6 => ZW.getD i.val zero) = ZW := rfl
lemma sampled (r : Row) : List.ofFn (sample r) = ZW.map (bit r) := by rw [← Zqs, List.map_ofFn]; rfl
lemma Znr : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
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
lemma Zha (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (ZB r (xN 0)).trans (Zbo 0 r)
  | ⟨1, _⟩ => exact (ZB r (xN 1)).trans (Zbo 1 r)
  | ⟨2, _⟩ => exact (ZB r (xN 2)).trans (Zbo 2 r)
  | ⟨3, _⟩ => exact (ZB r (xN 3)).trans (Zbo 3 r)
  | ⟨4, _⟩ => exact (ZB r (xN 4)).trans (Zbo 4 r)
  | ⟨5, _⟩ => exact (ZB r (xN 5)).trans (Zbo 5 r)
lemma Zns (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (Zha r)
  rw [he]; exact Znr r
lemma ZiS (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [ZB]; simp only [fOf, Zns]
lemma ZjJ (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates ZW).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← Znc, ZiF _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def ZhV (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
lemma ZiT (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (ZhV b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [Zha]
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
lemma Zjt (x : Fin 6 → Bool) :
    sample (ZhV (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [ZiT]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
lemma Zju {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates ZW).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates ZW).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← Zjt x]
  change (C.wires (List.ofFn (sample (ZhV (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← ZjJ C h C.output (ZhV (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', ZiS]
lemma Znt (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
lemma ZaE (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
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
      exact Znt g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma ZaZ (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, ZK g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [ZK, h, Bool.true_eq_false] at this
private lemma ZdA (gs : List Gate) (h : gs.countP ZK = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ ZK g = true ∧
      (∀ x ∈ pre, ZK x = false) ∧ (∀ x ∈ post, ZK x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : ZK g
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
      have hz0 : gs.countP ZK = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : ZK x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma ZbD (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma ZbE (p q : Nat) (hle : p &&& q = p) :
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
private lemma ZdB {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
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
private lemma Zbn (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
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
private lemma ZiU (gs : List Gate) :
    gs.countP ZK + gs.countP (fun q => !ZK q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases ZK g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def Zkg (T p0 p1 p2 p3 : Nat) : Bool :=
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
lemma ZcF {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2) {r s : Row}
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
    exact ⟨fun hm r s hl => ih.1 hm r s (ZcF hd hl),
      fun hm r1 r2 r3 r4 h12 h23 h34 => ih.2 hm r1 r2 r3 r4 (ZcF hd h12) (ZcF hd h23) (ZcF hd h34)⟩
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
noncomputable def fmass (f : Row → Row) (S : Finset Sig) : Nat := ∑ s ∈ S, cost (Zm f (observe s))
lemma ZaT (f : Row → Row) (x : Sig) (V : Finset Sig) :
    fmass f (insert x V) ≤ cost (Zm f (observe x)) + fmass f V := by
  classical
  by_cases hx : x ∈ V
  · rw [Finset.insert_eq_of_mem hx]; omega
  · unfold fmass; rw [Finset.sum_insert hx]
lemma Zcw (f : Row → Row) {x : Sig} {V : Finset Sig} (hx : x ∉ V) :
    fmass f (insert x V) = cost (Zm f (observe x)) + fmass f V := by
  classical
  unfold fmass; rw [Finset.sum_insert hx]
lemma Zar (f : Row → Row) (a : Sig) :
    Zm f (observe (neg a)) = inv (Zm f (observe a)) := by
  rw [ZjE]; rfl
lemma ZF.contract {T : Sig} {n k m S} (h : ZF T n k m S) (f : Row → Row)
    (nc : ¬Zz (Zm f (observe T))) :
    ∀ {roots : List (Zv Row)} {p bank}, ZE true roots p bank →
      (∀ s ∈ S, Zo true bank (Zm f (observe s))) →
      ∃ q next, ZE true roots q next ∧ Zo true next (Zm f (observe T)) ∧ q + fmass f S ≤ p + k := by
  refine ZF.ind (motive := fun k _ S => ∀ {roots : List (Zv Row)} {p bank}, ZE true roots p bank →
      (∀ s ∈ S, Zo true bank (Zm f (observe s))) →
      ∃ q next, ZE true roots q next ∧ Zo true next (Zm f (observe T)) ∧ q + fmass f S ≤ p + k) ?_ ?_ ?_ h
  · intro k _ _ roots p bank hp hs
    refine ⟨p, bank, hp, hs T (Finset.mem_singleton_self _), ?_⟩
    unfold fmass; rw [Finset.sum_singleton]; simp only [cost, nc, ite_false]; omega
  · intro k m U a b d hd hk _ _ _ hf ih roots p bank hp hs
    have ha := hs a (Finset.mem_insert_self _ _)
    have hb := hs b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨q1, n1, r1, hz, inc, le1⟩ := ZcS roots d (Or.inl hd) hp ha hb
    rw [← Zbm, ← ZfT] at hz le1
    have hs' : ∀ s ∈ insert (bin d a b) U, Zo true n1 (Zm f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hz
      · exact inc _ (hs s (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm)))
    obtain ⟨q, nx, r2, hT, le2⟩ := ih r1 hs'
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Zcw f hu] at le2
    have m1 := ZaT f a (insert b U)
    have m2 := ZaT f b U
    exact ⟨q, nx, r2, hT, by omega⟩
  · intro k m U a _ _ hf ih roots p bank hp hs
    have hs' : ∀ s ∈ insert (neg a) U, Zo true bank (Zm f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · rw [Zar]; exact ZaO rfl (hs a (Finset.mem_insert_self _ _))
      · exact hs s (Finset.mem_insert_of_mem hm)
    obtain ⟨q, nx, r2, hT, le2⟩ := ih hp hs'
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Zcw f hu, Zar, Zdc] at le2
    have m1 := ZaT f a U
    exact ⟨q, nx, r2, hT, by omega⟩
def ZaU (T Tp : Nat) : Bool := Nat.blt T (2 ^ 64) && (Nat.beq T Tp || Nat.beq T (Nat.xor Tp full))
lemma ZdC {x : Nat} : W (Nat.xor x full) = neg (W x) := by
  apply Zap; intro r; rw [Zai, ZB, ZB, ZaR]
  have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
  rw [hfr]; cases x.testBit r.val <;> rfl
lemma ZcG {T Tp : Nat} (h : ZaU T Tp = true) : W T = W Tp ∨ W T = neg (W Tp) := by
  simp only [ZaU, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with e | e
  · exact Or.inl (by rw [Nat.eq_of_beq_eq_true e])
  · exact Or.inr (by rw [Nat.eq_of_beq_eq_true e, ZdC])
lemma Zhb {T Tp : Nat} (h : ZaU T Tp = true) (f : Row → Row) {bank : List (Zv Row)}
    (ha : Zo true bank (Zm f (observe (W T)))) : Zo true bank (Zm f (observe (W Tp))) := by
  rcases ZcG h with e | e
  · rwa [← e]
  · rw [e, Zar] at ha
    have := ZaO rfl ha; rwa [ZaL] at this
lemma ZtL {T Tp : Nat} (h : ZaU T Tp = true) (f : Row → Row)
    (nc : ¬Zz (Zm f (observe (W Tp)))) : ¬Zz (Zm f (observe (W T))) := by
  rcases ZcG h with e | e
  · rwa [e]
  · rw [e, Zar]; intro hc; exact nc (ZaL (Zm f (observe (W Tp))) ▸ Zav hc)
def Zdf (k : Nat) (l : List Nat) (c : Zaf) : Bool :=
  match ZaD true c.1 c.2.2.2 l 0 with
  | none => false
  | some s0 => Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s0)
lemma Zkh (f : Row → Row) {l : List Nat} (nd : (l.map W).Nodup) :
    fmass f (l.map W).toFinset = mass (l.map (RF f)) := by
  classical
  unfold fmass mass
  rw [List.sum_toFinset _ nd, List.map_map, List.map_map]
  rfl
lemma Zoq {R : List Nat} {T Tp k : Nat} {l : List Nat} {c : Zaf} (hc : ZbX true R Tp c) (hr : ZaU T Tp = true)
    (nd : (l.map W).Nodup) (h : Zdf k l c = true) : ∀ n m, ¬ZF (W T) n k m (l.map W).toFinset := by
  intro n m run
  obtain ⟨f, roots, bank, dom, nc, hreach, hP, lo⟩ := hc
  unfold Zdf at h
  cases hr0 : ZaD true c.1 c.2.2.2 l 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h
    simp only [Nat.blt_eq, Nat.add_eq] at h
    obtain ⟨h1, hs0⟩ := Zbq dom hP l 0 s0 hr0
    have hs : ∀ s ∈ (l.map W).toFinset, Zo true bank (Zm f (observe s)) := by
      intro s hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      exact h1 x hx
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract f (ZtL hr f nc) hreach hs
    have hb := lo q nx r2 (Zhb hr f hT)
    rw [Zkh f nd] at le2
    have := ZjG dom l
    omega
def tbP (w r : Nat) : Bool := Zcr w (Nat.pow 2 r)
lemma Znu (w r : Nat) : tbP w r = w.testBit r := ZaH w r
def ZhW (T m p q : Nat) (l : List Nat) : Bool :=
  Nat.blt p 64 && Nat.blt q 64 && tbP T p && !(tbP T q) &&
  l.all (fun e => bif Nat.beq m 0 then (!(tbP e p) || tbP e q) else (tbP e p == tbP e q))
lemma ZiV {T k m p q : Nat} {l : List Nat} (h : ZhW T m p q l = true) :
    ∀ n, ¬ZF (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [ZhW, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', List.all_eq_true, Znu] at h
  obtain ⟨⟨⟨⟨hp, hq⟩, tp⟩, tq⟩, hl⟩ := h
  let r : Row := ⟨p, hp⟩
  let s : Row := ⟨q, hq⟩
  have tr : bit r (W T) = true := (ZB r T).trans tp
  have ts : bit s (W T) = false := (ZB s T).trans tq
  cases hm : Nat.beq m 0
  · obtain ⟨v, hv, hne⟩ := run.diff r s (by rw [tr, ts]; exact Bool.noConfusion)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have c := hl x hx
    simp only [hm, Bool.cond_false, beq_iff_eq] at c
    exact hne (by rw [ZB, ZB]; exact c)
  · have lr : LeS (l.map W).toFinset r s := by
      intro e he hre
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      have c := hl x hx
      simp only [hm, Bool.cond_true, Bool.or_eq_true, Bool.not_eq_true'] at c
      rw [ZB] at hre ⊢
      rcases c with c | c
      · change x.testBit p = true at hre; rw [c] at hre; exact Bool.noConfusion hre
      · exact c
    have := (run.markov).1 (Nat.eq_of_beq_eq_true hm) r s lr tr
    rw [ts] at this; exact Bool.noConfusion this
def ZdD (T m c : Nat) (l : List Nat) : Bool :=
  let r1 := c % 64
  let r2 := c / 64 % 64
  let r3 := c / 4096 % 64
  let r4 := c / 262144 % 64
  Nat.ble m 1 && tbP T r1 && !(tbP T r2) && tbP T r3 && !(tbP T r4) &&
  l.all (fun e => (!(tbP e r1) || tbP e r2) && (!(tbP e r2) || tbP e r3) && (!(tbP e r3) || tbP e r4))
lemma Zhc {T k m c : Nat} {l : List Nat} (h : ZdD T m c l = true) :
    ∀ n, ¬ZF (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [ZdD, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', List.all_eq_true, Znu, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hm, t1⟩, t2⟩, t3⟩, t4⟩, hl⟩ := h
  have l64 : ∀ x, x % 64 < 64 := fun x => Nat.mod_lt _ (by omega)
  let r1 : Row := ⟨c % 64, l64 _⟩
  let r2 : Row := ⟨c / 64 % 64, l64 _⟩
  let r3 : Row := ⟨c / 4096 % 64, l64 _⟩
  let r4 : Row := ⟨c / 262144 % 64, l64 _⟩
  have le : ∀ (i j : Row), (∀ x ∈ l, x.testBit i.val = true → x.testBit j.val = true) → LeS (l.map W).toFinset i j := by
    intro i j hij e he hre
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    rw [ZB] at hre ⊢; exact hij x hx hre
  have imp : ∀ {a b : Bool}, (a = false ∨ b = true) → a = true → b = true := by
    intro a b h ha; rcases h with h | h
    · rw [ha] at h; exact Bool.noConfusion h
    · exact h
  exact (run.markov).2 hm r1 r2 r3 r4
    (le r1 r2 fun x hx => imp (hl x hx).1.1) (le r2 r3 fun x hx => imp (hl x hx).1.2) (le r3 r4 fun x hx => imp (hl x hx).2)
    ((ZB _ _).trans t1) ((ZB _ _).trans t2) ((ZB _ _).trans t3) ((ZB _ _).trans t4)
def Zba (w : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => bif Nat.beq x w then xs else x :: Zba w xs
def ZjK (s : List Nat) (k m a b : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  [0, 1].flatMap fun o =>
    let z := nb o a b
    bif Nat.beq z 0 || Nat.beq z full || ZS z s then [] else
    [true, false].flatMap fun ka => [true, false].map fun kb => (z :: kept ka a (kept kb b rest), k - 1, m)
def ZjL (s : List Nat) (k m a : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  let z := Nat.xor a full
  bif ZS z s then [] else
  [true, false].map fun ka => (z :: kept ka a rest, k, m - 1)
def ZbP (s : List Nat) (k m : Nat) : List (List Nat × Nat × Nat) :=
  (bif Nat.blt 0 k then s.flatMap (fun a => s.flatMap (fun b =>
      bif Nat.blt a b then ZjK s k m a b (Zba b (Zba a s)) else [])) else []) ++
  (bif Nat.blt 0 m then s.flatMap (fun a => ZjL s k m a (Zba a s)) else [])
abbrev Zi := List Nat × Nat × Nat
def ZbQ (T : Nat) (cuts : List Zaf) (D : List Zi) (CH : List Nat) (kid : List Nat) (k m h : Nat) : Bool :=
  bif Nat.blt h cuts.length then (match nth cuts h with | some c => Zdf k kid c | none => false) else
  let h1 := h - cuts.length
  bif Nat.blt h1 D.length then (match nth D h1 with
    | some e => Nat.ble k e.2.1 && Nat.ble m e.2.2 && Nat.beq e.1.length kid.length && kid.all (fun x => ZS x e.1)
    | none => false) else
  let h2 := h1 - D.length
  bif Nat.blt h2 4096 then ZhW T m (h2 / 64) (h2 % 64) kid else
  match nth CH (h2 - 4096) with
  | some c => ZdD T m c kid
  | none => false
def ZhX (T : Nat) (CP : List Nat) (kid : List Nat) (m : Nat) : Bool :=
  CP.any (fun c => bif Nat.blt c 4096 then ZhW T m (c / 64) (c % 64) kid else ZdD T m (c - 4096) kid)
def Zbj (T : Nat) (cuts : List Zaf) (D : List Zi) (CH CP : List Nat) : List (List Nat × Nat × Nat) → List Nat → Option (List Nat)
  | [], hs => some hs
  | (kid, k, m) :: ks, hs =>
    bif Nat.blt (k + 1) kid.length || ZhX T CP kid m then Zbj T cuts D CH CP ks hs else
    match hs with
    | [] => none
    | h :: hs' => bif ZbQ T cuts D CH kid k m h then Zbj T cuts D CH CP ks hs' else none
def ZhY (T : Nat) (cuts : List Zaf) (D : List Zi) (CH CP : List Nat) (e : Zi) (hs : List Nat) : Option (List Nat) :=
  bif asc e.1 && !(ZS T e.1) then Zbj T cuts D CH CP (ZbP e.1 e.2.1 e.2.2) hs else none
def Zdo (T : Nat) (cuts : List Zaf) (D : List Zi) (CH CP : List Nat) : List Zi → List Nat → Bool
  | [], _ => true
  | e :: es, hs => match ZhY T cuts D CH CP e hs with
    | none => false
    | some hs' => Zdo T cuts D CH CP es hs'
def ZpC (WS : List (List Nat)) (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, c => bif Nat.beq c 0 then [] else Zdz WS (c % B - 1) :: ZpC WS B f (c / B)
def Zl (WS : List (List Nat)) (B t : Nat) (cs : List Nat) : List Zi :=
  cs.map (fun c => (ZpC WS B 16 (c / 4), t - c % 4, c % 4))
def unW (n : Nat) : Nat → List Nat
  | 0 => []
  | f + 1 => n % 18446744073709551616 :: unW (n / 18446744073709551616) f
def Zk (nc nD : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | p, h :: hs =>
    bif Nat.ble 1048576 h then (nc + (p + (h - 1048576) - 128)) :: Zk nc nD (p + (h - 1048576) - 128) hs
    else h :: Zk nc nD (bif Nat.ble nc h && Nat.blt h (nc + nD) then h - nc else p) hs
def ZpD (T : Nat) (e : Zi) : Prop := ∀ n, ¬ZF (W T) n e.2.1 e.2.2 (e.1.map W).toFinset
def Zd (T : Nat) (D : List Zi) : Prop := ∀ e ∈ D, ZpD T e
lemma ZdE (T : Nat) : Zd T [] := fun _ h => by cases h
lemma Za {T D1 D2} (h1 : Zd T D1) (h2 : Zd T D2) : Zd T (D1 ++ D2) := by
  intro e he; rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact h2 e h
lemma Zby {T cuts D CH CP} : ∀ (ks : List (List Nat × Nat × Nat)) (hs r : List Nat),
    Zbj T cuts D CH CP ks hs = some r → ∀ x ∈ ks, (Nat.blt (x.2.1 + 1) x.1.length || ZhX T CP x.1 x.2.2) = true ∨
      ∃ h, ZbQ T cuts D CH x.1 x.2.1 x.2.2 h = true
  | [], _, _, _ => fun _ hx => by cases hx
  | (kid, k, m) :: ks, hs, r, hc => by
    intro x hx
    unfold Zbj at hc
    cases he : (Nat.blt (k + 1) kid.length || ZhX T CP kid m)
    · rw [he] at hc; simp only [Bool.cond_false] at hc
      cases hs with
      | nil => cases hc
      | cons h hs' =>
        simp only at hc
        cases hh : ZbQ T cuts D CH kid k m h
        · rw [hh] at hc; cases hc
        · rw [hh] at hc; simp only [Bool.cond_true] at hc
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inr ⟨h, hh⟩
          · exact Zby ks hs' r hc x hx
    · rw [he] at hc; simp only [Bool.cond_true] at hc
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl he
      · exact Zby ks hs r hc x hx
lemma Zor {R : List Nat} {Tp T : Nat} {cuts : List Zaf} {D : List Zi} {CH CP : List Nat}
    (hraw : ZaU T Tp = true) (hcuts : ∀ x ∈ cuts, ZbX true R Tp x) (hD : Zd T D)
    {kid : List Nat} {k m : Nat} (nd : (kid.map W).Nodup)
    (h : (Nat.blt (k + 1) kid.length || ZhX T CP kid m) = true ∨ ∃ h, ZbQ T cuts D CH kid k m h = true) :
    ∀ n, ¬ZF (W T) n k m (kid.map W).toFinset := by
  intro n run
  rcases h with h | ⟨hh, h⟩
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · have := run.size
      rw [List.toFinset_card_of_nodup nd, List.length_map] at this
      simp only [Nat.blt_eq] at h; omega
    · obtain ⟨c, _, hc⟩ := List.any_eq_true.mp h
      cases hb : Nat.blt c 4096
      · rw [hb] at hc; exact Zhc hc n run
      · rw [hb] at hc; exact ZiV hc n run
  unfold ZbQ at h
  cases hb : Nat.blt hh cuts.length
  · rw [hb] at h; simp only [Bool.cond_false] at h
    cases hb1 : Nat.blt (hh - cuts.length) D.length
    · rw [hb1] at h; simp only [Bool.cond_false] at h
      cases hb2 : Nat.blt (hh - cuts.length - D.length) 4096
      · rw [hb2] at h; simp only [Bool.cond_false] at h
        cases hn : nth CH (hh - cuts.length - D.length - 4096) with
        | none => rw [hn] at h; exact Bool.noConfusion h
        | some c => rw [hn] at h; exact Zhc h n run
      · rw [hb2] at h; simp only [Bool.cond_true] at h
        exact ZiV h n run
    · rw [hb1] at h; simp only [Bool.cond_true] at h
      cases hn : nth D (hh - cuts.length) with
      | none => rw [hn] at h; exact Bool.noConfusion h
      | some e =>
        rw [hn] at h
        simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨hk, hm⟩, hl⟩, hsub⟩ := h
        have de := hD e (Zbu hn)
        have sub : (kid.map W).toFinset ⊆ (e.1.map W).toFinset := by
          intro v hv
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          have := hsub x hx
          simp only [ZS, List.any_eq_true] at this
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
      exact Zoq (hcuts c (Zbu hn)) hraw nd h n m run
lemma Zca {w : Nat} (hw : w < 2 ^ 64) : ∀ (l : List Nat), (∀ x ∈ l, x < 2 ^ 64) →
    (Zba w l).map W = (l.map W).erase (W w)
  | [], _ => rfl
  | x :: xs, h => by
    have ih := Zca hw xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases e : x = w
    · subst e; simp only [Zba, Nat.beq_refl, Bool.cond_true, List.map_cons, List.erase_cons_head]
    · have ne : W x ≠ W w := fun h' => e (ZcE (h x (List.mem_cons_self ..)) hw h')
      simp only [Zba, nbeq e, Bool.cond_false, List.map_cons]
      rw [List.erase_cons_tail (by simpa only [beq_iff_eq] using ne), ih]
lemma ZiW (w : Nat) : ∀ (l : List Nat), ∀ x ∈ Zba w l, x ∈ l
  | [], _, h => by cases h
  | y :: ys, x, h => by
    unfold Zba at h
    cases hb : Nat.beq y w
    · rw [hb] at h; simp only [Bool.cond_false] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ZiW w ys x h)
    · rw [hb] at h; simp only [Bool.cond_true] at h
      exact List.mem_cons_of_mem _ h
lemma Znv {d : Nat} (hd : d < 2) (a b : Sig) : bin d a b = bin d b a := by
  have : d = 0 ∨ d = 1 := by omega
  rcases this with rfl | rfl
  · simp only [bin, ite_true, BitVec.and_comm]
  · simp only [bin, Nat.reduceEqDiff, ite_false, ite_true, BitVec.or_comm]
lemma ZjM {z : Nat} {s : List Nat} (h : z ∈ s) : ZS z s = true :=
  List.any_eq_true.mpr ⟨z, h, Nat.beq_refl z⟩
lemma Zos (X : Sig) (U : Finset Sig) :
    (if decide (X ∈ U) then insert X (U.erase X) else U.erase X) = U := by
  by_cases h : X ∈ U
  · simp only [decide_eq_true h, ite_true, Finset.insert_erase h]
  · simp only [decide_eq_false h, Bool.false_eq_true, ite_false, Finset.erase_eq_of_notMem h]
lemma ZiX {z : Nat} {s : List Nat} (h : W z ∉ (s.map W).toFinset) : ZS z s = false := by
  cases hm1 : ZS z s
  · rfl
  · obtain ⟨w, hw, ew⟩ := List.any_eq_true.mp hm1
    exact absurd (List.mem_toFinset.mpr (List.mem_map_of_mem hw)) (by rw [Nat.eq_of_beq_eq_true ew]; exact h)
lemma Zki {R : List Nat} {Tp T : Nat} {cuts : List Zaf} {D : List Zi} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaU T Tp = true) (hcuts : ∀ x ∈ cuts, ZbX true R Tp x) (hD : Zd T D)
    {e : Zi} {hs r : List Nat} (h : ZhY T cuts D CH CP e hs = some r) : ZpD T e := by
  classical
  obtain ⟨s, k, m⟩ := e
  unfold ZhY at h
  cases hst : (asc s && !(ZS T s))
  · rw [hst] at h; cases h
  rw [hst] at h; simp only [Bool.cond_true] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hst
  obtain ⟨hasc, hTs⟩ := hst
  obtain ⟨snd, swnd⟩ := ZgX hasc
  have s64 := (ZiH hasc).2
  have allk := Zby _ hs r h
  have memS : ∀ {A : Sig}, A ∈ (s.map W).toFinset → ∃ a ∈ s, W a = A := by
    intro A hA; exact List.mem_map.mp (List.mem_toFinset.mp hA)
  have kill : ∀ x ∈ ZbP s k m, (x.1.map W).Nodup → ∀ n, ¬ZF (W T) n x.2.1 x.2.2 (x.1.map W).toFinset :=
    fun x hx nd => Zor hraw hcuts hD nd (allk x hx)
  have s64' : ∀ x ∈ s, x < 2 ^ 64 := s64
  intro n run
  cases n with
  | zero =>
    obtain ⟨eq, _⟩ := run
    have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [ZcE (s64 a ha) hT ea] at ha
    rw [ZjM ha] at hTs; exact Bool.noConfusion hTs
  | succ n =>
  rcases run with ⟨eq, _⟩ | ⟨U, A, B, d, hd, hk, hS, hA, hB, hAB, hf, tail⟩ | ⟨U, A, hm, hS, hA, hf, tail⟩
  · have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [ZcE (s64 a ha) hT ea] at ha
    rw [ZjM ha] at hTs; exact Bool.noConfusion hTs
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
        rw [ZfV]; rcases hcase with ⟨ex, ey⟩ | ⟨ex, ey⟩
        · rw [ex, ey]
        · rw [ex, ey, Znv hd]
      have hf' : W (nb d x y) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
      let rest := Zba y (Zba x s)
      let ka := decide (W x ∈ U)
      let kb := decide (W y ∈ U)
      let kid : List Nat × Nat × Nat := (nb d x y :: kept ka x (kept kb y rest), k - 1, m)
      have rest_map : rest.map W = ((s.map W).erase (W x)).erase (W y) := by
        have h1 := Zca (s64 x hx) s s64'
        have h2 := Zca (s64 y hy) (Zba x s) (fun t ht => s64 t (ZiW _ _ t ht))
        rw [h1] at h2; exact h2
      have kmem : kid ∈ ZbP s k m := by
        unfold ZbP
        apply List.mem_append_left
        rw [Nat.blt_eq.mpr hk]; simp only [Bool.cond_true]
        refine List.mem_flatMap.mpr ⟨x, hx, List.mem_flatMap.mpr ⟨y, hy, ?_⟩⟩
        rw [Nat.blt_eq.mpr hxy]; simp only [Bool.cond_true]
        unfold ZjK
        refine List.mem_flatMap.mpr ⟨d, by have : d = 0 ∨ d = 1 := by omega
                                           rcases this with rfl | rfl <;> simp, ?_⟩
        have c1 : (Nat.beq (nb d x y) 0 || Nat.beq (nb d x y) full || ZS (nb d x y) s) = false := by
          simp only [Bool.or_eq_false_iff]
          exact ⟨⟨nbeq fun e => zp.1 (by rw [Zeq, e]; rfl), nbeq fun e => zp.2 (by rw [Zeq, e, Znf])⟩, ZiX hf'⟩
        dsimp only; rw [c1]; simp only [Bool.cond_false]
        exact List.mem_flatMap.mpr ⟨ka, by cases ka <;> simp, List.mem_map.mpr ⟨kb, by cases kb <;> simp, rfl⟩⟩
      have kmap : kid.1.map W = W (nb d x y) :: kept ka (W x) (kept kb (W y) (((s.map W).erase (W x)).erase (W y))) := by
        simp only [kid, List.map_cons, ZbT, ← rest_map]
      have restS : (((s.map W).erase (W x)).erase (W y)).toFinset = (U.erase (W x)).erase (W y) := by
        rw [Zbi (swnd.erase _), Zbi swnd, Seq]
        ext j; simp only [Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
               fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
      have hxy' : W x ≠ W y := fun e => (Nat.ne_of_lt hxy) (ZcE (s64 x hx) (s64 y hy) e)
      have kfin : (kid.1.map W).toFinset = insert (bin d (W a) (W b)) U := by
        rw [kmap, List.toFinset_cons, ZaM, ZaM, restS, Zeq]
        congr 1
        exact ZaG (W x) (W y) U
      have rnd : (((s.map W).erase (W x)).erase (W y)).Nodup := (swnd.erase _).erase _
      have xr : W x ∉ ((s.map W).erase (W x)).erase (W y) := fun h => swnd.not_mem_erase (List.mem_of_mem_erase h)
      have yr : W y ∉ ((s.map W).erase (W x)).erase (W y) := (swnd.erase _).not_mem_erase
      have nd : (kid.1.map W).Nodup := by
        rw [kmap]
        refine List.nodup_cons.mpr ⟨?_, ZaC ka _ _ (ZaC kb _ _ rnd yr) ?_⟩
        · intro hz
          apply hf'
          apply List.mem_toFinset.mpr
          rcases Zaw hz with e | hz
          · rw [e]; exact List.mem_map_of_mem hx
          rcases Zaw hz with e | hz
          · rw [e]; exact List.mem_map_of_mem hy
          · exact List.mem_of_mem_erase (List.mem_of_mem_erase hz)
        · intro hz; rcases Zaw hz with e | hz
          · exact hxy' e
          · exact xr hz
      exact kill kid kmem nd n (kfin ▸ tail)
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · exact key a b ha hb hlt (Or.inl ⟨rfl, rfl⟩)
    · exact key b a hb ha hlt (Or.inr ⟨rfl, rfl⟩)
  · obtain ⟨a, ha, rfl⟩ := memS (hS ▸ Finset.mem_insert_self _ _)
    have Zeq : neg (W a) = W (Nat.xor a full) := ZdC.symm
    have hf' : W (Nat.xor a full) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
    let rest := Zba a s
    let ka := decide (W a ∈ U)
    let kid : List Nat × Nat × Nat := (Nat.xor a full :: kept ka a rest, k, m - 1)
    have rest_map : rest.map W = (s.map W).erase (W a) := Zca (s64 a ha) s s64'
    have kmem : kid ∈ ZbP s k m := by
      unfold ZbP
      apply List.mem_append_right
      rw [Nat.blt_eq.mpr hm]; simp only [Bool.cond_true]
      refine List.mem_flatMap.mpr ⟨a, ha, ?_⟩
      unfold ZjL
      dsimp only; rw [ZiX hf']; simp only [Bool.cond_false]
      exact List.mem_map.mpr ⟨ka, by cases ka <;> simp, rfl⟩
    have kmap : kid.1.map W = W (Nat.xor a full) :: kept ka (W a) ((s.map W).erase (W a)) := by
      simp only [kid, List.map_cons, ZbT, ← rest_map]
    have kfin : (kid.1.map W).toFinset = insert (neg (W a)) U := by
      rw [kmap, List.toFinset_cons, ZaM, Zbi swnd, hS, Zeq]
      congr 1
      rw [Finset.erase_insert_eq_erase]
      exact Zos (W a) U
    have nd : (kid.1.map W).Nodup := by
      rw [kmap]
      refine List.nodup_cons.mpr ⟨?_, ZaC ka _ _ (swnd.erase _) swnd.not_mem_erase⟩
      intro hz
      apply hf'
      apply List.mem_toFinset.mpr
      rcases Zaw hz with e | hz
      · rw [e]; exact List.mem_map_of_mem ha
      · exact List.mem_of_mem_erase hz
    exact kill kid kmem nd n (kfin ▸ tail)
lemma ZiY {R : List Nat} {Tp T : Nat} {cuts : List Zaf} {D : List Zi} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaU T Tp = true) (hcuts : ∀ x ∈ cuts, ZbX true R Tp x) (hD : Zd T D) :
    ∀ (D' : List Zi) (hs : List Nat), Zdo T cuts D CH CP D' hs = true → Zd T D'
  | [], _, _ => ZdE T
  | e :: es, hs, h => by
    unfold Zdo at h
    cases hst : ZhY T cuts D CH CP e hs with
    | none => rw [hst] at h; exact Bool.noConfusion h
    | some hs' =>
      rw [hst] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Zki hT hraw hcuts hD hst
      · exact ZiY hT hraw hcuts hD es hs' h x hx
lemma ZcW {l : List Sig} {i : Nat} {x : Sig} (h : l.getD i zero = x) (hx : x ≠ zero) : x ∈ l := by
  rw [List.getD_eq_getElem?_getD] at h
  cases e : l[i]? with
  | none => rw [e] at h; exact absurd h.symm hx
  | some y => rw [e] at h; simp only [Option.getD_some] at h; rw [← h]; exact List.mem_of_getElem? e
lemma Zkj (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper (gv w g)) (hn : gv w g ∉ w) :
    (ZK g = false ∧ ∃ d a b, d < 2 ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ gv w g = bin d a b) ∨
    (ZK g = true ∧ ∃ a ∈ w, proper a ∧ gv w g = neg a) := by
  cases hg : ZK g
  · left
    refine ⟨rfl, ?_⟩
    have e : w.map (nrm false) = w := by
      conv_rhs => rw [← List.map_id w]
      exact List.map_congr_left (fun a _ => Zbz a)
    have r := Zol false w g h (fun _ => hg)
    rw [e] at r
    rcases r with r | ⟨_, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
    · unfold ZaF represented at r; rw [Zbz] at r
      exact absurd hp (r.resolve_left hn)
    · rw [Zbz] at eq
      exact ⟨d, a, b, by rcases hd with hd | ⟨hd, _⟩; exact hd; exact Bool.noConfusion hd, ha, hb, pa, pb, hab, eq⟩
  · right
    refine ⟨rfl, ?_⟩
    obtain ⟨o, l⟩ := g
    have ho : o = GateOp.not := by cases o <;> simp only [ZK] at hg <;> first | rfl | exact Bool.noConfusion hg
    subst ho
    cases l with
    | nil => exact absurd hp (by simp only [gv, List.map_nil, List.headD_nil]; exact fun h => h.2 (by decide))
    | cons i l =>
      have hv : gv w ⟨GateOp.not, i :: l⟩ = neg (w.getD i zero) := rfl
      rw [hv] at hp ⊢
      have pa := ZbS hp
      exact ⟨w.getD i zero, ZcW rfl pa.1, pa, rfl⟩
lemma Zot {T : Sig} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper T) (hout : T ∈ execute gs w) :
    ∃ n S, ZF T n (gs.countP (fun g => !ZK g)) (gs.countP ZK) S ∧ ∀ a ∈ S, a ∈ w := by
  classical
  induction gs generalizing w with
  | nil => exact ⟨0, {T}, ZF.stop' 0 _ _ hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨n, S, run, sub⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha)) hout
    have c1 : (g :: gs).countP (fun g => !ZK g) = gs.countP (fun g => !ZK g) + (if ZK g then 0 else 1) := by
      rw [List.countP_cons]; try (cases ZK g <;> simp)
    have c2 : (g :: gs).countP ZK = gs.countP ZK + (if ZK g then 1 else 0) := by
      rw [List.countP_cons]; try (cases ZK g <;> simp)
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
      rcases Zkj w g (legal g (List.mem_cons_self ..)) zp hzw with ⟨hg, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩ | ⟨hg, a, ha, pa, eq⟩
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
lemma Zjv {T p0 p1 p2 p3 : Nat} (hnm : Zkg T p0 p1 p2 p3 = true) (C : Circuit)
    (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) : 2 ≤ C.gates.countP ZK := by
  classical
  simp only [Zkg, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  have twoNots : 2 ≤ C.gates.countP ZK := by
    by_contra hlt2
    have hle1 : C.gates.countP ZK ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := Znr ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP ZK) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, ZK g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        ZaE C.gates (ZaZ C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (ZbE p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP ZK = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := ZdA C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [ZK, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        ZaE pre (ZaZ pre lgpre hpre) (x p0) (x p1) rfl (ZbE p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        ZaE pre (ZaZ pre lgpre hpre) (x p1) (x p2) rfl (ZbE p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        ZaE pre (ZaZ pre lgpre hpre) (x p2) (x p3) rfl (ZbE p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [ZbD, ZbD]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [ZbD, ZbD]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := Zbn g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := Zbn g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := ZdB l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply ZaE post (ZaZ post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := Zbn g hgop hpre01 hv1
        have hstep01 := ZdB l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply ZaE post (ZaZ post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  exact twoNots
lemma Zdp {T Tp V Lf p0 p1 p2 p3 : Nat} {E}
    (hraw : ZaU T Tp = true) (hnm : Zkg T p0 p1 p2 p3 = true)
    (hB : Zw Tp [0, 1, 2, 3, 4, 5] E = true) (hf : ZP true [0, 1, 2, 3, 4, 5] Tp Lf) (hV : V ≤ Lf + 3)
    (hroot : Zd T [([0, 1, 2, 3, 4, 5].map xN, V - 3, 2)])
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have two := Zjv hnm C legal correct
  have hsum := ZiU C.gates
  have b := ZbA hB
  have hT64 : T < 2 ^ 64 := by simp only [ZaU, Bool.and_eq_true, Nat.blt_eq] at hraw; exact hraw.1
  have pT : proper (W T) := by
    rcases ZcG hraw with e | e
    · rw [e]; exact b.2.2.2.2.2
    · rw [e]; apply ZbS; rw [ZiD]; exact b.2.2.2.2.2
  have goalEq : (execute C.gates ZW).getD C.output zero = W T := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (ZjJ C legal C.output r).trans ((correct (sample r)).trans (ZiS T r).symm)
  obtain ⟨n, S, run, sub⟩ := Zot C.gates ZW legal pT (ZcW goalEq pT.1)
  have eqS : S = ZW.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha)
      have hd' : bit r (W T) ≠ bit s (W T) := by
        rcases ZcG hraw with e | e
        · rwa [e]
        · rw [e, Zai, Zai]; intro h'; exact hd (by simpa only [Bool.not_inj_iff] using h')
      obtain ⟨v, hv, hne⟩ := run.diff r s hd'
      by_cases veq : v = a
      · exact veq ▸ hv
      · exact absurd (iso v (sub v hv) veq) hne
  rw [eqS] at run
  by_cases m3 : 3 ≤ C.gates.countP ZK
  · have nc : ¬Zz (Zm id (observe (W T))) := ZaX pT
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract id nc (ZE.start (u := true) (roots := ZW.map observe))
      (fun s hs => Or.inl (List.mem_map_of_mem (List.mem_toFinset.mp hs)))
    have := hf q nx r2 (Zhb hraw id hT)
    omega
  · have m2 : C.gates.countP ZK = 2 := by omega
    rw [m2] at run
    have run' := run.mono (k' := V - 3) (m' := 2) (by omega) (Nat.le_refl _)
    have e : (([0, 1, 2, 3, 4, 5].map xN).map W).toFinset = ZW.toFinset := by
      simp only [ZW, Zag, List.map_map]; rfl
    exact hroot _ (List.mem_singleton_self _) n (by rw [e]; exact run')
def w0 : Nat := 0xaaaaaaaaaaaaaaaa
def w1 : Nat := 0xff00ff00ff00ff00
def w2 : Nat := 0xcccccccccccccccc
def w3 : Nat := 0xf0f0f0f0f0f0f0f0
def w4 : Nat := 0xffff0000ffff0000
def w5 : Nat := 0xffffffff00000000
def w6 : Nat := 0xffff000000000000
def w7 : Nat := 0xffffffffcccccccc
def w8 : Nat := 0xcccc0000cccc0000
def w9 : Nat := 0x33333333
def w10 : Nat := 0xf0f0f0f0c0c0c0c0
def w11 : Nat := 0xffff0000cccc0000
def w12 : Nat := 0xcccccccc00000000
def w13 : Nat := 0xeeeeaaaaeeeeaaaa
def w14 : Nat := 0xffffff00ff00ff00
def w15 : Nat := 0xff000000ff000000
def w16 : Nat := 0xffffaaaaffffaaaa
def w17 : Nat := 0xaa00aa00aa00aa00
def w18 : Nat := 0xaaaaaaaa00000000
def w19 : Nat := 0x8888888888888888
def w20 : Nat := 0xf0f00000c0c00000
def w21 : Nat := 0xf0f00000f0f0
def w22 : Nat := 0xeeeeeeeeeeeeeeee
def w23 : Nat := 0xf0f0f0f0f000f000
def w24 : Nat := 0xf000f000f000f000
def w25 : Nat := 0xfffff0f0fffff0f0
def w26 : Nat := 0xffaaffaaffaaffaa
def w27 : Nat := 0xffccff00ffccff00
def w28 : Nat := 0xffffccccffffcccc
def w29 : Nat := 0xf0f00000f0f00000
def w30 : Nat := 0xffffffffaaaaaaaa
def w31 : Nat := 0xffccffccffccffcc
def w32 : Nat := 0xf0f0f000f0f0f000
def w33 : Nat := 0xf0f0f0f3f3f3f3f
def w34 : Nat := 0xcccc0000ffff3333
def w35 : Nat := 0xf0f0f000f000f000
def w36 : Nat := 0xaaaaaaaaaa00aa00
def w37 : Nat := 0xf0f00000f0000000
def w38 : Nat := 0xffffff00ffffff00
def w39 : Nat := 0x1111111111111111
def w40 : Nat := 0xffffffffff00ff00
def w41 : Nat := 0xaaaaaa00aa00aa00
def w42 : Nat := 0xffffffffaa00aa00
def w43 : Nat := 0xffffaaaaaaaaaaaa
def w44 : Nat := 0x1111555511115555
def w45 : Nat := 0xff00ff0000000000
def w46 : Nat := 0xffffff00ffccff00
def w47 : Nat := 0xcccc000000000000
def w48 : Nat := 0xfcfcfcfcfcfcfcfc
def w49 : Nat := 0xeeeeeeeecccccccc
def w50 : Nat := 0xffff0000ffff3333
def w51 : Nat := 0xf0f0f0f0fff0fff
def w52 : Nat := 0xaaaa0000aaaa0000
def w53 : Nat := 0xffffaaaa00000000
def w54 : Nat := 0x4444444444444444
def w55 : Nat := 0xcc00cc00cc00cc
def w56 : Nat := 0xffffffff88888888
def w57 : Nat := 0x1111111133333333
def w58 : Nat := 0xaaaaaaaa88888888
def w59 : Nat := 0xa0a0a0a0a0a0a0a
def w60 : Nat := 0xeecceecceecceecc
def w61 : Nat := 0xffffffffcccc0000
def w62 : Nat := 0xffff0000ff000000
def w63 : Nat := 0xffccccccffcccccc
def w64 : Nat := 0xffaaffaaff00ff00
def w65 : Nat := 0xf0f00000f0f0000
def w66 : Nat := 0xeeeeeeee00000000
def w67 : Nat := 0xff00ff00cc00cc00
def w68 : Nat := 0xffffaaaaeeeeaaaa
def w69 : Nat := 0xcccc8888cccc8888
def w70 : Nat := 0xaaaaaaaabbbbbbbb
def w71 : Nat := 0xffffcccccccccccc
def w72 : Nat := 0xaaa0aaa0aaa0aaa
def w73 : Nat := 0xff00f000ff00f000
def w74 : Nat := 0xcc00cc00cc00cc00
def w75 : Nat := 0xff88ff88ff88ff88
def w76 : Nat := 0xaaaa8888aaaa8888
def w77 : Nat := 0x3333000033330000
def w78 : Nat := 0xff000000ff00
def w79 : Nat := 0xffffffffffff0000
def w80 : Nat := 0xffffff0000000000
def w81 : Nat := 0xf0f0f0f0c000c000
def w82 : Nat := 0xffffaaaacccc8888
def w83 : Nat := 0xfcccfcccfcccfccc
def w84 : Nat := 0xffffffffeeeeeeee
def w85 : Nat := 0xff00ff00ee00ee00
def w86 : Nat := 0x3030303030303030
def w87 : Nat := 0xffccffcc00000000
def w88 : Nat := 0x33ff33ff
def w89 : Nat := 0xffff000033333333
def w90 : Nat := 0xff00cc00ff00cc00
def w91 : Nat := 0xf000f000f000f00
def w92 : Nat := 0xffffffffcc00cc00
def w93 : Nat := 0xeeeeeeeeaaaaaaaa
def w94 : Nat := 0xffffffffffccffcc
def w95 : Nat := 0xccccccccffffffff
def w96 : Nat := 0xaaaaaaaaaa88aa88
def w97 : Nat := 0xf0f0f0f0e0e0e0e0
def w98 : Nat := 0xffaaffaaff88ff88
def w99 : Nat := 0x555511115555
def w100 : Nat := 0x555533337777
def w101 : Nat := 0xfcfc0000fcfc
def w102 : Nat := 0x5544554455445544
def w103 : Nat := 0xffccffcccccccccc
def w104 : Nat := 0xffff0000cc000000
def w105 : Nat := 0xf500f500f500f500
def w106 : Nat := 0xf030f030f030f030
def w107 : Nat := 0xcccccccc88888888
def w108 : Nat := 0xff00ff00aa00aa00
def w109 : Nat := 0xf0f0f0f0f0c0f0c0
def w110 : Nat := 0xffffaa00aa00aa00
def w111 : Nat := 0x11115555113355ff
def w112 : Nat := 0xaaaa0000aaaa
def w113 : Nat := 0xaa88aa88aa88aa88
def w114 : Nat := 0xaaaaaa00aaaaaa00
def w115 : Nat := 0xff00aa00ff00aa00
def w116 : Nat := 0xffaaaaaaffaaaaaa
def w117 : Nat := 0x11111111
def w118 : Nat := 0xeeccaa00eeccaa00
def w119 : Nat := 0xeeeeaaaaeeccaa00
def w120 : Nat := 0xffff00ccffff00cc
def w121 : Nat := 0xa0a0a0a0a0a0a0a0
def w122 : Nat := 0xffaaffaaaaaaaaaa
def w123 : Nat := 0xaaaaaa00aa88aa00
def w124 : Nat := 0xf0f0f000f0c0f000
def w125 : Nat := 0xf0f0f000f0f0f0
def w126 : Nat := 0xff00f000ff00f0
def w127 : Nat := 0xff330000ff330000
def w128 : Nat := 0xf000f000f000f0
def w129 : Nat := 0xff000000ff0000
def w130 : Nat := 0xffaa0000ffaa0000
def w131 : Nat := 0x5555000055550000
def w132 : Nat := 0xc0c0c0c0c0c0c0c0
def w133 : Nat := 0xeeee0000eeee0000
def w134 : Nat := 0xaaaa000000000000
def w135 : Nat := 0xffffcccc00000000
def w136 : Nat := 0xeecceeccaa00aa00
def w137 : Nat := 0xff000000cc000000
def w138 : Nat := 0xffff0000eeee0000
def w139 : Nat := 0xf0f0000000000000
def w140 : Nat := 0xcc0ccc00cc0ccc
def w141 : Nat := 0xff005500ff005500
def w142 : Nat := 0xf0fcf0fcf0fcf0fc
def w143 : Nat := 0xffff3030ffff3030
def w144 : Nat := 0xfff0fff0fff0fff0
def w145 : Nat := 0xffcc0000ffcc0000
def w146 : Nat := 0xcccccccccc00cc00
def w147 : Nat := 0xff00000000000000
def w148 : Nat := 0xffaaffaa00000000
def w149 : Nat := 0xffffffff33333333
def w150 : Nat := 0xf0f0fff0f0f0fff
def w151 : Nat := 0xeeeeeeeeeecceecc
def w152 : Nat := 0xeeeeaaaa00000000
def w153 : Nat := 0xf0f0f00000000000
def w154 : Nat := 0xffff0000ffcc0000
def w155 : Nat := 0xafafafafafffafff
def w156 : Nat := 0xf0f0fff0fff0fff
def w157 : Nat := 0x1111111111331133
def w158 : Nat := 0xfff0ff00ffc0ff00
def w159 : Nat := 0xaa888888aa888888
def w160 : Nat := 0xff000f00ff000f00
def w161 : Nat := 0xf0f0c0c0f0f0c0c
def w162 : Nat := 0xeeeecccceeeecccc
def w163 : Nat := 0xbabababababababa
def w164 : Nat := 0xccc0ccc0ccc0ccc
def w165 : Nat := 0x8a8a8a8a8a8a8a8a
def w166 : Nat := 0xffff8888ffff8888
def w167 : Nat := 0xfaaafaaafaaafaaa
def w168 : Nat := 0x5500550055005500
def w169 : Nat := 0xff00ff00ff000000
def w170 : Nat := 0xffff0000aaaa0000
def w171 : Nat := 0x22222222
def w172 : Nat := 0xff00ff00ff33ff33
def w173 : Nat := 0xeeee0000cccc0000
def w174 : Nat := 0xcccc0000ffff0000
def w175 : Nat := 0xffff0f0fffff3f3f
def w176 : Nat := 0xafafafafbfbfbfbf
def w177 : Nat := 0xc0c00000c0c00000
def w178 : Nat := 0xcfcf0f0fffff3f3f
def w179 : Nat := 0xaa00aa00aa00aa
def w180 : Nat := 0xffccddccffccddcc
def w181 : Nat := 0xf0fff0f0f0fff0f0
def w182 : Nat := 0xf5f5f0f0f5f5f0f0
def w183 : Nat := 0xffff00f0ffff00f0
def w184 : Nat := 0xf0f000f0f0f000f0
def w185 : Nat := 0xff00cc00ff00cc
def w186 : Nat := 0x5555444455554444
def w187 : Nat := 0x88cc88cc88cc88cc
def w188 : Nat := 0xcfcf0000cfcf0000
def w189 : Nat := 0xcccc0000cccc
def w190 : Nat := 0xc0c0c0c0c0c0c0c
def w191 : Nat := 0xfafafafafafafafa
def w192 : Nat := 0xcccccc00cccccc00
def w193 : Nat := 0xffccffccff00ff00
def w194 : Nat := 0xcccccccccccc0000
def w195 : Nat := 0xee00ee00ee00ee00
def w196 : Nat := 0xffffffffffffcccc
def w197 : Nat := 0x33003300
def w198 : Nat := 0xa0a0a0a0a000a000
def w199 : Nat := 0xcccccccc88008800
def w200 : Nat := 0xeecceecc00000000
def w201 : Nat := 0xaa88aa00aa88aa00
def w202 : Nat := 0xaaaaaaaa88008800
def w203 : Nat := 0xffffffffeecceecc
def w204 : Nat := 0xeeeeaaaaaaaaaaaa
def w205 : Nat := 0x11331133
def w206 : Nat := 0xaa00aa00bb33bb33
def w207 : Nat := 0xc0c00000c0000000
def w208 : Nat := 0xf0f00000c0000000
def w209 : Nat := 0xfafaaaaaeaeaaaaa
def w210 : Nat := 0xeeeeaaaaee00aa00
def w211 : Nat := 0x1111555511ff55ff
def w212 : Nat := 0xf544f544f544f544
def w213 : Nat := 0xfff0ccc0fff0ccc
def w214 : Nat := 0xfff0f000fff0f0
def w215 : Nat := 0xfff00f00fff00f0
def w216 : Nat := 0xf0000000f0000000
def w217 : Nat := 0xf3f30000f3f30000
def w218 : Nat := 0xa0a0f0f0a0a0f0f0
def w219 : Nat := 0xf000f0f0f000f0f0
def w220 : Nat := 0xffff0c0cffff0c0c
def w221 : Nat := 0xff0f0000ff0f0000
def w222 : Nat := 0xff0aff0aff0aff0a
def w223 : Nat := 0xff0cff0cff0cff0c
def w224 : Nat := 0xf3f3f0f0f3f3f0f0
def w225 : Nat := 0xcccccc00cccccc
def w226 : Nat := 0xf0ff0f00f0ff0f0
def w227 : Nat := 0xccccfcfcccccfcfc
def w228 : Nat := 0xfcfcccccfcfccccc
def w229 : Nat := 0xf5f50000f5f50000
def w230 : Nat := 0xa0f0a0f0a0f0a0f0
def w231 : Nat := 0x2222222222222222
def w232 : Nat := 0xffffaaaaffff0000
def w233 : Nat := 0xcc88cc88cc88cc88
def w234 : Nat := 0xdddddddddddddddd
def w235 : Nat := 0xc0c0c000c0c0c000
def w236 : Nat := 0xc0c0c0c0c000c000
def w237 : Nat := 0xf000f000c000c000
def w238 : Nat := 0xfafafafaeaeaeaea
def w239 : Nat := 0xf0f0f0f0f0f0c0c0
def w240 : Nat := 0xffff000088880000
def w241 : Nat := 0xffff0000aa000000
def w242 : Nat := 0xffffffffaa88aa88
def w243 : Nat := 0xffffffaaff00ff00
def w244 : Nat := 0xff000000ff003300
def w245 : Nat := 0xffff000033330000
def w246 : Nat := 0x505050515151515
def w247 : Nat := 0xf0f0f0f3fff3fff
def w248 : Nat := 0xdddd1111dddd1111
def w249 : Nat := 0xf0000000c0000000
def w250 : Nat := 0xfa00fa00ea00ea00
def w251 : Nat := 0xcfcf0fffcfcf0fff
def w252 : Nat := 0xeeeeaa00ee00aa00
def w253 : Nat := 0xeeeeaa00eeccaa00
def w254 : Nat := 0x111155ff113355ff
def w255 : Nat := 0x111155ff11ff55ff
def w256 : Nat := 0xaaffaa00aaffaa
def w257 : Nat := 0xccf0fc00ccf0fc
def w258 : Nat := 0xa0aff0a0a0aff0a
def w259 : Nat := 0xa8a0a8a0a8a0a8a
def w260 : Nat := 0xfffff030fffff030
def w261 : Nat := 0xfcc0fcc0fcc0fcc
def w262 : Nat := 0xfcf00cc0fcf00cc
def w263 : Nat := 0xff33f030ff33f030
def w264 : Nat := 0xe0e0e0e0e0e0e0e
def w265 : Nat := 0xf0a0f0a0f0a0f0a
def w266 : Nat := 0xf0c0f0c0f0c0f0c
def w267 : Nat := 0x4444cccc4444cccc
def w268 : Nat := 0x7777000077770000
def w269 : Nat := 0xbbbb0000bbbb0000
def w270 : Nat := 0xf0faf0faf0faf0fa
def w271 : Nat := 0xf4f4f4f4f4f4f4f4
def w272 : Nat := 0xffaa0000ffaa
def w273 : Nat := 0xaaaaaa00aaaaaa
def w274 : Nat := 0xf0ff0000f0ff0000
def w275 : Nat := 0xa0afafa0a0afafa
def w276 : Nat := 0xf00ff000f00ff00
def w277 : Nat := 0xf0fcccc0f0fcccc
def w278 : Nat := 0xfff00000fff0000
def w279 : Nat := 0x3333f0f03333f0f0
def w280 : Nat := 0xcfcfcccccfcfcccc
def w281 : Nat := 0xb0b0b0b0b0b0b0b0
def w282 : Nat := 0xf000ff00f000ff00
def w283 : Nat := 0xf0a0f0a0f0a0f0a0
def w284 : Nat := 0xffff4444ffff4444
def w285 : Nat := 0xff00ffaaff00ffaa
def w286 : Nat := 0xf8f8f8f8f8f8f8f8
def w287 : Nat := 0xddccddccddccddcc
def w288 : Nat := 0x5544444455444444
def w289 : Nat := 0xf500f000f500f000
def w290 : Nat := 0xfdccfdccfdccfdcc
def w291 : Nat := 0xffccfcccffccfccc
def w292 : Nat := 0x5050505050505050
def w293 : Nat := 0x3300330033003300
def w294 : Nat := 0xcccc0c0ccccc0c0c
def w295 : Nat := 0xccccffccccccffcc
def w296 : Nat := 0xecececececececec
def w297 : Nat := 0xfcfc0000fcfc0000
def w298 : Nat := 0xfff00000fff00000
def w299 : Nat := 0x8888000088880000
def w300 : Nat := 0x8888888800000000
def w301 : Nat := 0xcc000000cc000000
def w302 : Nat := 0xeeaaeeaaeeaaeeaa
def w303 : Nat := 0xffffffffff000000
def w304 : Nat := 0xaa88aa88aa00aa00
def w305 : Nat := 0xee00ee00aa00aa00
def w306 : Nat := 0xeecc0000eecc0000
def w307 : Nat := 0xeeeeaaaacccc0000
def w308 : Nat := 0xfafafafafaaafaaa
def w309 : Nat := 0xff88ff8888888888
def w310 : Nat := 0xffeeffeecccccccc
def w311 : Nat := 0xffcc0000cccc0000
def w312 : Nat := 0xffccffccaa88aa88
def w313 : Nat := 0xffccffcceecceecc
def w314 : Nat := 0xffffeeeecccccccc
def w315 : Nat := 0xffffffcccccccccc
def w316 : Nat := 0xffffff00cccccc00
def w317 : Nat := 0xffccff00ff00ff00
def w318 : Nat := 0xeeaaaaaaeeaaaaaa
def w319 : Nat := 0xcccccccc33333333
def w320 : Nat := 0xff000000ff333333
def w321 : Nat := 0xffffffff33003300
def w322 : Nat := 0xcccccccceeeeeeee
def w323 : Nat := 0x3333333333
def w324 : Nat := 0xff333333ff
def w325 : Nat := 0x111133333333
def w326 : Nat := 0x11001133333333
def w327 : Nat := 0x505050505550555
def w328 : Nat := 0xa0a00000a0000000
def w329 : Nat := 0xeeeeaaaacccc8888
def w330 : Nat := 0xf0f0a0a0c0c08080
def w331 : Nat := 0xf0f0f000c0c0c000
def w332 : Nat := 0xf0f0f0c0c0c0c0c0
def w333 : Nat := 0xfafa0000eaea0000
def w334 : Nat := 0xfff00000ffc00000
def w335 : Nat := 0xffffaa00eeccaa00
def w336 : Nat := 0xffffffaaffccff88
def w337 : Nat := 0xcccc0000eeee2222
def w338 : Nat := 0xffff000033003300
def w339 : Nat := 0x55ff113355ff
def w340 : Nat := 0x505555515155555
def w341 : Nat := 0x1111555533337777
def w342 : Nat := 0x8f8f8f8f8fff8fff
def w343 : Nat := 0xcccc0000dddd1111
def w344 : Nat := 0xcccc8888ffffbbbb
def w345 : Nat := 0xcfcf0f0fcfff0fff
def w346 : Nat := 0xeaeaaaaaeaaaaaaa
def w347 : Nat := 0xeaeaaaaaeaeaaaaa
def w348 : Nat := 0xeeeeaa00aa00aa00

def Zdg : Nat := 7378697629483820646
def ZiZ : List Nat := [0,1]
def ZtM : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
lemma Zgd : Zw Zdg ZiZ ZtM = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZtN : List ZD := []
lemma Zqt : ∀ p ∈ ZtN, Zc true ZiZ Zdg p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZxJ : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zkk : ZI := (ZxJ.map (ZL true ZtN),[],[[]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwk : ZG true ZiZ Zdg Zkk := ZC (Zu Zqt (by decide +kernel)) (by decide +kernel)
def Zwl : List Nat := [2,4]
def Zwm : List Nat := [1,8]
def ZtO := Zf Zkk.cuts
def ZtP := Zf (Zkk.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtQ : ZH true ZiZ Zdg ZtM Zkk 0 0 3 2 2 4 5 15 Zwl Zwm ZtO ZtP := Zx Zgd Zwk (by decide +kernel)
set_option maxRecDepth 16384 in
def ZxK : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zja : List (List Nat) := [[w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtR : Zr true Zdg 2 Zja := Zj (nl := 0) (nx := []) (Zb ZxK 0 []) ZtQ (Zs true Zdg 1) rfl rfl (by decide +kernel)
def ZyR := Zf Zja
set_option maxRecDepth 16384 in
lemma ZyS : 1 = Zja.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zkl : ZP true ZiZ Zdg 3 := Zt Zgd ZtR (by decide +kernel)

def Zcx : Nat := 3182967604875373612
def Zge : List Nat := [0,1,2]
def ZtS : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
lemma Zdh : Zw Zcx Zge ZtS = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZtT : Zc true Zge Zcx (170,3,[1,2],false) := Zn (w := 1) Zdh Zgd Zkl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zou : List ZD := [(170,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqu : ∀ p ∈ Zou, Zc true Zge Zcx p := by
  intro p hp
  simp only [Zou, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZtT
set_option maxRecDepth 16384 in
def ZxL : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zkm : ZI := (ZxL.map (ZL true Zou),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwn : ZG true Zge Zcx Zkm := ZC (Zu Zqu (by decide +kernel)) (by decide +kernel)
def Zwo : List Nat := [4,8,32]
def Zwp : List Nat := [1,2,16,64,128]
def ZtU := Zf Zkm.cuts
def ZtV := Zf (Zkm.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtW : ZH true Zge Zcx ZtS Zkm 1 1 31 3 5 32 1057 32767 Zwo Zwp ZtU ZtV := Zx Zdh Zwn (by decide +kernel)
set_option maxRecDepth 16384 in
def ZxM : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zjb : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtX : Zr true Zcx 3 Zjb := Zj (nl := 0) (nx := []) (Zb ZxM 2 [480]) ZtW (Zs true Zcx 2) rfl rfl (by decide +kernel)
def ZyT := Zf Zjb
set_option maxRecDepth 16384 in
lemma ZyU : 1 = Zjb.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zkn : ZP true Zge Zcx 4 := Zt Zdh ZtX (by decide +kernel)

def Zcy : Nat := 3241515293398019324
def Zgf : List Nat := [0,1,2,3]
def ZtY : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
lemma Zdi : Zw Zcy Zgf ZtY = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZtZ : Zc true Zgf Zcy (65280,4,[0,1,2],false) := Zn (w := 8) Zdi Zdh Zkn (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zov : List ZD := [(65280,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqv : ∀ p ∈ Zov, Zc true Zgf Zcy p := by
  intro p hp
  simp only [Zov, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZtZ
set_option maxRecDepth 16384 in
def ZxN : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zko : ZI := (ZxN.map (ZL true Zov),[],[[]],[2,3,4,5,6,7,10,11,13],[0,1,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwq : ZG true Zgf Zcy Zko := ZC (Zu Zqv (by decide +kernel)) (by decide +kernel)
def Zwr : List Nat := [4,8,16,32,64,128,1024,2048,8192]
def Zws : List Nat := [1,2,256,512,4096,16384,32768]
def Zua := Zf Zko.cuts
def Zub := Zf (Zko.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuc : ZH true Zgf Zcy ZtY Zko 1 1 127 9 7 128 72624976668147841 9223372036854775807 Zwr Zws Zua Zub := Zx Zdi Zwq (by decide +kernel)
set_option maxRecDepth 16384 in
def ZxO : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zjc : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zud : Zr true Zcy 4 Zjc := Zj (nl := 0) (nx := []) (Zb ZxO 2 [1504]) Zuc (Zs true Zcy 3) rfl rfl (by decide +kernel)
def ZyV := Zf Zjc
set_option maxRecDepth 16384 in
lemma ZyW : 1 = Zjc.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zkp : ZP true Zgf Zcy 5 := Zt Zdi Zud (by decide +kernel)

def Zcz : Nat := 4485090715960753726
def Zgg : List Nat := [0,1,2]
def Zue : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
lemma Zgh : Zw Zcz Zgg Zue = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zuf : Zc true Zgg Zcz (85,3,[1,2],false) := Zn (w := 0) Zgh Zgd Zkl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zow : List ZD := [(85,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqw : ∀ p ∈ Zow, Zc true Zgg Zcz p := by
  intro p hp
  simp only [Zow, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zuf
set_option maxRecDepth 16384 in
def ZxP : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zkq : ZI := (ZxP.map (ZL true Zow),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwt : ZG true Zgg Zcz Zkq := ZC (Zu Zqw (by decide +kernel)) (by decide +kernel)
def Zwu : List Nat := [2,4,8,16,32]
def Zwv : List Nat := [1,64,128]
def Zug := Zf Zkq.cuts
def Zuh := Zf (Zkq.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zui : ZH true Zgg Zcz Zue Zkq 1 1 7 5 3 8 4681 32767 Zwu Zwv Zug Zuh := Zx Zgh Zwt (by decide +kernel)
set_option maxRecDepth 16384 in
def ZxQ : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zjd : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuj : Zr true Zcz 3 Zjd := Zj (nl := 0) (nx := []) (Zb ZxQ 2 [480]) Zui (Zs true Zcz 2) rfl rfl (by decide +kernel)
def ZyX := Zf Zjd
set_option maxRecDepth 16384 in
lemma ZyY : 1 = Zjd.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zox : ZP true Zgg Zcz 4 := Zt Zgh Zuj (by decide +kernel)

def ZcA : Nat := 4539134736135503614
def Zgi : List Nat := [0,1,2,3]
def Zuk : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
lemma Zgj : Zw ZcA Zgi Zuk = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zul : Zc true Zgi ZcA (65280,4,[0,1,2],false) := Zn (w := 8) Zgj Zgh Zox (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zoy : List ZD := [(65280,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqx : ∀ p ∈ Zoy, Zc true Zgi ZcA p := by
  intro p hp
  simp only [Zoy, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zul
set_option maxRecDepth 16384 in
def ZxR : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zkr : ZI := (ZxR.map (ZL true Zoy),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zww : ZG true Zgi ZcA Zkr := ZC (Zu Zqx (by decide +kernel)) (by decide +kernel)
def Zwx : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192]
def Zwy : List Nat := [1,256,16384,32768]
def Zum := Zf Zkr.cuts
def Zun := Zf (Zkr.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuo : ZH true Zgi ZcA Zuk Zkr 1 1 15 12 4 16 18764998447377 281474976710655 Zwx Zwy Zum Zun := Zx Zgj Zww (by decide +kernel)
set_option maxRecDepth 16384 in
def ZxS : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zje : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zup : Zr true ZcA 4 Zje := Zj (nl := 0) (nx := []) (Zb ZxS 2 [1504]) Zuo (Zs true ZcA 3) rfl rfl (by decide +kernel)
def ZyZ := Zf Zje
set_option maxRecDepth 16384 in
lemma Zza : 1 = Zje.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zoz : ZP true Zgi ZcA 5 := Zt Zgj Zup (by decide +kernel)

def ZcB : Nat := 790393795055717112
def Zgk : List Nat := [0,1,2,3]
def Zuq : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
lemma Zjf : Zw ZcB Zgk Zuq = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zur : Zc true Zgk ZcB (13107,4,[0,2,3],false) := Zn (w := 0) Zjf Zdh Zkn (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZoA : List ZD := [(13107,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqy : ∀ p ∈ ZoA, Zc true Zgk ZcB p := by
  intro p hp
  simp only [ZoA, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zur
set_option maxRecDepth 16384 in
def ZxT : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zks : ZI := (ZxT.map (ZL true ZoA),[],[[]],[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwz : ZG true Zgk ZcB Zks := ZC (Zu Zqy (by decide +kernel)) (by decide +kernel)
def ZwA : List Nat := [8,16,32,64,128,512,2048]
def ZwB : List Nat := [1,2,4,256,1024,4096,8192,16384,32768]
def Zus := Zf Zks.cuts
def Zut := Zf (Zks.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuu : ZH true Zgk ZcB Zuq Zks 1 1 511 7 9 512 18049651735527937 9223372036854775807 ZwA ZwB Zus Zut := Zx Zjf Zwz (by decide +kernel)
set_option maxRecDepth 16384 in
def ZxU : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zjg : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuv : Zr true ZcB 4 Zjg := Zj (nl := 0) (nx := []) (Zb ZxU 2 [1504]) Zuu (Zs true ZcB 3) rfl rfl (by decide +kernel)
def Zzb := Zf Zjg
set_option maxRecDepth 16384 in
lemma Zzc : 1 = Zjg.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuw : ZP true Zgk ZcB 5 := Zt Zjf Zuv (by decide +kernel)

def Zdj : Nat := 16918593107414149834
def Zjh : List Nat := [0,1,2,3]
def Zux : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
lemma Zkt : Zw Zdj Zjh Zux = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zuy : List ZD := []
lemma Zqz : ∀ p ∈ Zuy, Zc true Zjh Zdj p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZxV : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zku : ZI := (ZxV.map (ZL true Zuy),[],[[]],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwC : ZG true Zjh Zdj Zku := ZC (Zu Zqz (by decide +kernel)) (by decide +kernel)
def ZwD : List Nat := [2,8,64,128,512,2048,8192,16384,32768]
def ZwE : List Nat := [1,4,16,32,256,1024,4096]
def Zuz := Zf Zku.cuts
def ZuA := Zf (Zku.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuB : ZH true Zjh Zdj Zux Zku 0 0 127 9 7 128 72624976668147841 9223372036854775807 ZwD ZwE Zuz ZuA := Zx Zkt ZwC (by decide +kernel)
set_option maxRecDepth 16384 in
def ZxW : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zji : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuC : Zr true Zdj 3 Zji := Zj (nl := 0) (nx := []) (Zb ZxW 0 []) ZuB (Zs true Zdj 2) rfl rfl (by decide +kernel)
def Zzd := Zf Zji
set_option maxRecDepth 16384 in
lemma Zze : 1 = Zji.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuD : ZP true Zjh Zdj 4 := Zt Zkt ZuC (by decide +kernel)

def Zdk : Nat := 9870352142957185274
def Zjj : List Nat := [0,1,2,3]
def ZuE : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
lemma Zkv : Zw Zdk Zjj ZuE = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZuF : List ZD := []
lemma ZqA : ∀ p ∈ ZuF, Zc true Zjj Zdk p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZxX : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zkw : ZI := (ZxX.map (ZL true ZuF),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwF : ZG true Zjj Zdk Zkw := ZC (Zu ZqA (by decide +kernel)) (by decide +kernel)
def ZwG : List Nat := [2,8,16,32,64,128,2048,32768]
def ZwH : List Nat := [1,4,256,512,1024,4096,8192,16384]
def ZuG := Zf Zkw.cuts
def ZuH := Zf (Zkw.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuI : ZH true Zjj Zdk ZuE Zkw 0 0 255 8 8 256 72340172838076673 18446744073709551615 ZwG ZwH ZuG ZuH := Zx Zkv ZwF (by decide +kernel)
set_option maxRecDepth 16384 in
def ZxY : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zjk : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuJ : Zr true Zdk 3 Zjk := Zj (nl := 0) (nx := []) (Zb ZxY 0 []) ZuI (Zs true Zdk 2) rfl rfl (by decide +kernel)
def Zzf := Zf Zjk
set_option maxRecDepth 16384 in
lemma Zzg : 1 = Zjk.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuK : ZP true Zjj Zdk 4 := Zt Zkv ZuJ (by decide +kernel)

def ZcC : Nat := 7957419012188434030
def Zgl : List Nat := [0,1,2]
def ZuL : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
lemma Zdl : Zw ZcC Zgl ZuL = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZuM : Zc true Zgl ZcC (240,3,[0,1],false) := Zn (w := 4) Zdl Zgd Zkl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZoB : List ZD := [(240,3,[0,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqB : ∀ p ∈ ZoB, Zc true Zgl ZcC p := by
  intro p hp
  simp only [ZoB, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZuM
set_option maxRecDepth 16384 in
def ZxZ : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zkx : ZI := (ZxZ.map (ZL true ZoB),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwI : ZG true Zgl ZcC Zkx := ZC (Zu ZqB (by decide +kernel)) (by decide +kernel)
def ZwJ : List Nat := [2,4,8,32,64]
def ZwK : List Nat := [1,16,128]
def ZuN := Zf Zkx.cuts
def ZuO := Zf (Zkx.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuP : ZH true Zgl ZcC ZuL Zkx 1 1 7 5 3 8 4681 32767 ZwJ ZwK ZuN ZuO := Zx Zdl ZwI (by decide +kernel)
set_option maxRecDepth 16384 in
def Zya : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zjl : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuQ : Zr true ZcC 3 Zjl := Zj (nl := 0) (nx := []) (Zb Zya 2 [480]) ZuP (Zs true ZcC 2) rfl rfl (by decide +kernel)
def Zzh := Zf Zjl
set_option maxRecDepth 16384 in
lemma Zzi : 1 = Zjl.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zky : ZP true Zgl ZcC 4 := Zt Zdl ZuQ (by decide +kernel)

def Zdm : Nat := 12442509728149187756
def Zjm : List Nat := [0,1,2]
def ZuR : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
lemma Zdn : Zw Zdm Zjm ZuR = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZuS : List ZD := []
lemma ZqC : ∀ p ∈ ZuS, Zc true Zjm Zdm p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def Zyb : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zkz : ZI := (Zyb.map (ZL true ZuS),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwL : ZG true Zjm Zdm Zkz := ZC (Zu ZqC (by decide +kernel)) (by decide +kernel)
def ZwM : List Nat := [4,8,32,128]
def ZwN : List Nat := [1,2,16,64]
def ZuT := Zf Zkz.cuts
def ZuU := Zf (Zkz.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuV : ZH true Zjm Zdm ZuR Zkz 0 0 15 4 4 16 4369 65535 ZwM ZwN ZuT ZuU := Zx Zdn ZwL (by decide +kernel)
set_option maxRecDepth 16384 in
def Zyc : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zjn : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuW : Zr true Zdm 2 Zjn := Zj (nl := 0) (nx := []) (Zb Zyc 0 []) ZuV (Zs true Zdm 1) rfl rfl (by decide +kernel)
def Zzj := Zf Zjn
set_option maxRecDepth 16384 in
lemma Zzk : 1 = Zjn.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zjo : ZP true Zjm Zdm 3 := Zt Zdn ZuW (by decide +kernel)

def Zcb : Nat := 3327647950551526958
def ZdF : List Nat := [0,1,2]
def ZpE : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
lemma Zak : Zw Zcb ZdF ZpE = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZpF : List ZD := []
lemma ZoC : ∀ p ∈ ZpF, Zc true ZdF Zcb p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZwO : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZhZ : ZI := (ZwO.map (ZL true ZpF),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuX : ZG true ZdF Zcb ZhZ := ZC (Zu ZoC (by decide +kernel)) (by decide +kernel)
def ZuY : List Nat := [2,4,8,32]
def ZuZ : List Nat := [1,16,64,128]
def ZqD := Zf ZhZ.cuts
def ZqE := Zf (ZhZ.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqF : ZH true ZdF Zcb ZpE ZhZ 0 0 15 4 4 16 4369 65535 ZuY ZuZ ZqD ZqE := Zx Zak ZuX (by decide +kernel)
set_option maxRecDepth 16384 in
def ZwP : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zgm : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqG : Zr true Zcb 2 Zgm := Zj (nl := 0) (nx := []) (Zb ZwP 0 []) ZqF (Zs true Zcb 1) rfl rfl (by decide +kernel)
def Zyd := Zf Zgm
set_option maxRecDepth 16384 in
lemma Zye : 1 = Zgm.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zan : ZP true ZdF Zcb 3 := Zt Zak ZqG (by decide +kernel)

def Zbd : Nat := 255020220199601034
def Zcc : List Nat := [0,1,2,3]
def ZpG : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
lemma ZcH : Zw Zbd Zcc ZpG = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZqH : Zc true Zcc Zbd (43690,3,[3,2,1],true) := Zn (w := 1) ZcH Zdn Zjo (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZqI : Zc true Zcc Zbd (3855,3,[0,3,1],false) := Zn (w := 0) ZcH Zak Zan (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZkA : List ZD := [(43690,3,[3,2,1],true),(3855,3,[0,3,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoD : ∀ p ∈ ZkA, Zc true Zcc Zbd p := by
  intro p hp
  simp only [ZkA, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ZqH
  · exact ZqI
set_option maxRecDepth 16384 in
def ZwQ : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
set_option maxRecDepth 16384 in
def Zia : ZI := (ZwQ.map (ZL true ZkA),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zva : ZG true Zcc Zbd Zia := ZC (Zu ZoD (by decide +kernel)) (by decide +kernel)
def Zvb : List Nat := [2,8,128,256,512]
def Zvc : List Nat := [1,4,16,32,64,1024,2048,4096,8192,16384,32768]
def ZqJ := Zf Zia.cuts
def ZqK := Zf (Zia.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjN : ZH true Zcc Zbd ZpG Zia 2 2 2047 5 11 2048 17600780175361 36028797018963967 Zvb Zvc ZqJ ZqK := Zx ZcH Zva (by decide +kernel)
set_option maxRecDepth 16384 in
def ZpH : List (List Nat) := [[0,2,3,1]]
set_option maxRecDepth 16384 in
def Zgn : List (List Nat) := [[w179,w2,w3,w1],[w0,w2,w48,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqL : Zr true Zbd 3 Zgn := Zj (nl := 0) (nx := []) (Zb ZpH 0 []) ZjN (Zs true Zbd 2) rfl rfl (by decide +kernel)
def ZqM := Zf Zgn
set_option maxRecDepth 16384 in
lemma ZqN : 2 = Zgn.length := rfl
set_option maxRecDepth 16384 in
def Zgo : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqO : Zr true Zbd 4 Zgo := Zj (nl := 2) (nx := ZqM) (Zb ZpH 4 [12816]) ZjN ZqL ZqN rfl (by decide +kernel)
def Zyf := Zf Zgo
set_option maxRecDepth 16384 in
lemma Zyg : 1 = Zgo.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpI : ZP true Zcc Zbd 5 := Zt ZcH ZqO (by decide +kernel)

def Zcd : Nat := 12154274953883855020
def ZdG : List Nat := [0,1,2,3]
def ZpJ : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
lemma Zib : Zw Zcd ZdG ZpJ = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZpK : List ZD := []
lemma ZoE : ∀ p ∈ ZpK, Zc true ZdG Zcd p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZwR : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zic : ZI := (ZwR.map (ZL true ZpK),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvd : ZG true ZdG Zcd Zic := ZC (Zu ZoE (by decide +kernel)) (by decide +kernel)
def Zve : List Nat := [4,8,32,128,2048,8192,32768]
def Zvf : List Nat := [1,2,16,64,256,512,1024,4096,16384]
def ZqP := Zf Zic.cuts
def ZqQ := Zf (Zic.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqR : ZH true ZdG Zcd ZpJ Zic 0 0 511 7 9 512 18049651735527937 9223372036854775807 Zve Zvf ZqP ZqQ := Zx Zib Zvd (by decide +kernel)
set_option maxRecDepth 16384 in
def ZwS : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zgp : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqS : Zr true Zcd 3 Zgp := Zj (nl := 0) (nx := []) (Zb ZwS 0 []) ZqR (Zs true Zcd 2) rfl rfl (by decide +kernel)
def Zyh := Zf Zgp
set_option maxRecDepth 16384 in
lemma Zyi : 1 = Zgp.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpL : ZP true ZdG Zcd 4 := Zt Zib ZqS (by decide +kernel)

def ZM : Nat := 773485230361934008
def ZZ : List Nat := [0,1,2,3,4]
def ZpM : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,6,14),(4,0,16)]
set_option maxHeartbeats 0 in
lemma Zad : Zw ZM ZZ ZpM = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZqT : Zc true ZZ ZM (858993459,5,[0,2,4,3],false) := Zn (w := 0) Zad Zdi Zkp (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZqU : Zc true ZZ ZM (2863311530,5,[1,2,4,3],false) := Zn (w := 1) Zad Zgj Zoz (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZqV : Zc true ZZ ZM (4278255360,5,[0,1,2,4],false) := Zn (w := 8) Zad Zjf Zuw (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZqW : Zc true ZZ ZM (65535,4,[2,0,1,3],false) := Zn (w := 0) Zad Zkt ZuD (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZqX : Zc true ZZ ZM (4294901760,4,[3,2,1,0],true) := Zn (w := 16) Zad Zkv ZuK (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZqY : Zc true ZZ ZM (572662306,4,[2,4,3],false) := Zn (w := 1) Zad Zdl Zky (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZqZ : Zc true ZZ ZM (1431655765,5,[2,3,1,4],false) := Zn (w := 0) Zad ZcH ZpI (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zra : Zc true ZZ ZM (252645135,4,[0,4,1,3],false) := Zn (w := 0) Zad Zib ZpL (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zrb : Zc true ZZ ZM (855651072,4,[0,2,4],false) := Zn (w := 8) Zad Zdh Zkn (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zrc : Zc true ZZ ZM (3233857728,3,[0,3,4],false) := Zn (w := 6) Zad Zak Zan (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZoF : Zc true ZZ ZM (255,3,[0,2,1],false) := Zn (w := 0) Zad Zdn Zjo (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZoG : Zc true ZZ ZM (1347440720,3,[4,1,3],true) := Zn (w := 4) Zad Zdn Zjo (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZoH : Zc true ZZ ZM (983055,3,[0,4,1],false) := Zn (w := 0) Zad Zdn Zjo (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZoI : Zc true ZZ ZM (3422604288,3,[0,2,4],false) := Zn (w := 10) Zad Zak Zan (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZoJ : Zc true ZZ ZM (2852170240,4,[1,2,4],false) := Zn (w := 9) Zad Zgh Zox (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZoK : Zc true ZZ ZM (286331153,3,[2,4,3],false) := Zn (w := 0) Zad Zak Zan (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZoL : Zc true ZZ ZM (570434048,3,[2,4],false) := Zn (w := 9) Zad Zgd Zkl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZkB : List ZD := [(858993459,5,[0,2,4,3],false),(2863311530,5,[1,2,4,3],false),(4278255360,5,[0,1,2,4],false),(65535,4,[2,0,1,3],false),(4294901760,4,[3,2,1,0],true),(572662306,4,[2,4,3],false),(1431655765,5,[2,3,1,4],false),(252645135,4,[0,4,1,3],false),(855651072,4,[0,2,4],false),(3233857728,3,[0,3,4],false),(255,3,[0,2,1],false),(1347440720,3,[4,1,3],true),(983055,3,[0,4,1],false),(3422604288,3,[0,2,4],false),(2852170240,4,[1,2,4],false),(286331153,3,[2,4,3],false),(570434048,3,[2,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoM : ∀ p ∈ ZkB, Zc true ZZ ZM p := by
  intro p hp
  simp only [ZkB, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ZqT
  · exact ZqU
  · exact ZqV
  · exact ZqW
  · exact ZqX
  · exact ZqY
  · exact ZqZ
  · exact Zra
  · exact Zrb
  · exact Zrc
  · exact ZoF
  · exact ZoG
  · exact ZoH
  · exact ZoI
  · exact ZoJ
  · exact ZoK
  · exact ZoL
set_option maxRecDepth 16384 in
def ZwT : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(1,[(0,1,3)]),(10,[]),(11,[]),(12,[]),(6,[(2,0,3)]),(13,[]),(14,[]),(15,[]),(16,[]),(6,[(1,1,2)])]
set_option maxRecDepth 16384 in
def Zid : ZI := (ZwT.map (ZL true ZkB),[],[[]],[3,4,5,7,11,12,13,14,15,16,17,19,20,21,23,25,27],[0,1,2,6,8,9,10,18,22,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvg : ZG true ZZ ZM Zid := ZC (Zu ZoM (by decide +kernel)) (by decide +kernel)
def Zvh : List Nat := [8,16,32,128,2048,4096,8192,16384,32768,65536,131072,524288,1048576,2097152,8388608,33554432,134217728]
def Zvi : List Nat := [1,2,4,64,256,512,1024,262144,4194304,16777216,67108864,268435456,536870912,1073741824,2147483648]
def Zrd := Zf Zid.cuts
def Zre := Zf (Zid.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZaP : ZH true ZZ ZM ZpM Zid 20 20 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) Zvh Zvi Zrd Zre := Zx Zad Zvg (by decide +kernel)
set_option maxRecDepth 16384 in
def ZbF : List (List Nat) := [[18,5,11,9,8,13,6,4,16,15,12,7,17,14,20,21],[22,23,24,25,26,27,29,28,30,31,32,36,33,39,38,34],[37,35,42,45,47,46,44,43,41,48,40,3,53,52,54,50],[49,51,56,55,57,59,58,76,70,74,75,71,72,63,67,77],[68,60,61,64,62,65,66,73,69,19,165,78,79,141,149,92],[109,93,89,122,124,90,95,133,91,142,143,144,150,153,94,88],[86,179,96,84,81,80,82,87,85,83,123,118,148,104,103,138],[139,110,97,108,107,145,112,147,113,157,158,166,114,151,136,98],[154,105,181,115,155,180,152,99,156,167,168,171,134,130,174,135],[146,127,159,128,100,131,172,160,175,163,120,121,137,176,111,116],[140,117,101,161,102,162,178,106,119,126,129,132,125,170,169,164],[173,177,195,189,197,198,200,199,194,192,186,183,184,202,190,204],[205,191,182,196,187,206,193,188,213,208,10,2,214,207,209,185],[201,203,211,212,210,215,278,289,290,292,280,243,260,220,228,216],[217,244,249,284,286,1,232,272,265,240,266,273,283,281,245,262],[257,256,269,259,258,255,271,248,242,238,241,234,235,237,229,230],[221,285,0,263,267,233,261,239,293,268,294]]
set_option maxRecDepth 16384 in
def Zgq : List (List Nat) := [[w101,w102,w24,w4],[w24,w212,w48,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrf : Zr true ZM 3 Zgq := Zj (nl := 0) (nx := []) (Zb ZbF 0 []) ZaP (Zs true ZM 2) rfl rfl (by decide +kernel)
def Zrg := Zf Zgq
set_option maxRecDepth 16384 in
lemma Zrh : 2 = Zgq.length := rfl
set_option maxRecDepth 16384 in
def Zgr : List (List Nat) := [[w59,w2,w15,w26,w25],[w72,w3,w83,w26,w4],[w54,w76,w3,w90,w4],[w21,w72,w2,w1,w28],[w21,w54,w2,w105,w4],[w21,w102,w2,w24,w4],[w101,w0,w24,w31,w4],[w55,w159,w3,w15,w4],[w55,w76,w3,w15,w4],[w55,w0,w3,w160,w28],[w125,w59,w2,w26,w4],[w72,w24,w48,w31,w4],[w102,w24,w48,w4],[w21,w213,w0,w2,w1],[w101,w102,w3,w1,w4],[w256,w0,w3,w63,w4],[w257,w0,w3,w1,w28],[w125,w161,w0,w2,w1],[w214,w0,w2,w24,w25],[w258,w0,w2,w1,w25],[w259,w2,w1,w4,w260],[w261,w0,w24,w48,w4],[w262,w0,w2,w3,w15],[w215,w0,w2,w15,w25],[w213,w0,w2,w3,w15],[w0,w2,w3,w15,w263],[w0,w106,w63,w4],[w0,w3,w15,w63,w120],[w2,w24,w3,w212,w4],[w140,w0,w3,w73,0xffff0cccffff0ccc],[w140,w0,0xf0fcfcfcf0fcfcfc,w73,w4],[w102,w3,w141,w180,w4],[w2,w3,w105,w212,w4],[w2,w3,0xf555c444f555c444,w1,w4],[w2,w3,0xfaaaf888faaaf888,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjO : Zr true ZM 4 Zgr := Zj (nl := 2) (nx := Zrg) (Zb ZbF 19 [0x33b32e04b4b3b0e3,0x1b4b0335503b]) ZaP Zrf Zrh rfl (by decide +kernel)
def ZjP := Zf Zgr
set_option maxRecDepth 16384 in
lemma ZjQ : 35 = Zgr.length := rfl
set_option maxRecDepth 16384 in
def Zhd : List (List Nat) := [[w0,w2,w3,w90,w4],[w0,w2,w3,w73,w4],[w0,w3,w83,w1,w4],[w0,w3,w1,w63,w4],[w126,w0,w2,w3,w73,w4],[w0,w2,w216,w3,w1,w28],[w0,w2,w216,w3,w26,w4],[w21,w55,w0,w3,w1,w28],[w21,w59,w54,w2,w1,w4],[w21,w59,w2,w1,w26,w4],[w21,w77,w121,w0,w2,w1],[w21,w54,w0,w3,w1,w28],[w21,w121,w0,w2,w1,w28],[w21,w0,w2,w24,w1,w28],[w21,w0,w2,w24,w26,w4],[w21,w0,w2,w24,w31,w4],[w21,w0,w2,w3,w217,w1],[w21,w0,w2,w181,w1,w4],[w21,w0,w2,w182,w1,w4],[w78,w59,w0,w2,w1,w25],[w55,w65,w0,w2,w3,w15],[w55,w0,w2,w3,w15,w25],[w55,w0,w29,w3,w1,w28],[w55,w0,w3,w48,w15,w4],[w55,w0,w3,w15,w63,w4],[w55,w0,w3,w15,w4,w28],[w55,w0,w3,w90,w4],[w55,w0,w3,w63,w4],[w126,w0,w2,w24,w4,w25],[w126,w0,w2,w3,w15,w25],[w59,w0,w2,w15,w1,w25],[w59,w2,w24,w3,w26,w4],[w59,w2,w3,w15,w26,w4],[w59,w2,w1,w26,w4,w25],[w72,w2,w24,w3,w26,w4],[w65,w0,w2,w3,w15,w26],[w65,w0,w2,w3,w1,w183],[w54,w52,w3,w1,w4,w28],[w54,w76,w3,w1,w4,w28],[w54,w0,w29,w3,w1,w28],[w54,w162,w3,w1,w4],[w218,w0,w2,w1,w4,w25],[w0,w2,w24,w3,w15,w28],[w0,w2,w24,w181,w4],[w0,w2,w24,w48,w15,w4],[w0,w2,w24,w15,w25],[w0,w2,w24,w26,w4,w25],[w0,w2,w219,w1,w4,w25],[w0,w2,w29,w3,w1,w220],[w0,w2,w3,w15,w26,w25],[w0,w2,w3,w15,w120],[w0,w2,w3,w15,w183],[w0,w2,w3,w1,w221,w25],[w0,w24,w48,w31,w4],[w0,w106,w48,w1,w4],[w0,w3,w1,w127,w28],[w163,w3,w48,w1,w4],[w2,w3,w105,w26,w4],[w112,w0,w3,w83,w1,w4],[w112,w0,w3,w1,w63,w4],[w21,w72,w2,w1,w4],[w21,w264,w0,w2,w1,w4],[w21,w265,w0,w2,w1,w4],[w21,w266,w0,w2,w1,w4],[w21,w267,w0,w3,w1,w4],[w21,w102,w2,w3,w1,w4],[w21,w268,w0,w2,w3,w1],[w21,w113,w2,w3,w1,w4],[w21,w0,w269,w2,w3,w1],[w21,w0,w2,w3,w1,w127],[w21,w0,w2,w3,w222,w4],[w21,w0,w2,w3,w223,w4],[w21,w0,w2,w270,w1,w4],[w21,w0,w2,w142,w1,w4],[w21,w0,w2,w271,w1,w4],[w21,w0,w2,w105,w4],[w21,w0,w162,w3,w1,w4],[w101,w55,w0,w3,w1,w4],[w101,w91,w0,w2,w1,w4],[w101,w54,w0,w3,w1,w4],[w101,w0,w2,w24,w1,w4],[w101,w0,w22,w3,w1,w4],[w101,w0,w3,w1,w31,w4],[w78,w161,w0,w2,w3,w1],[w78,w0,w2,w3,w224,w1],[w272,w65,w0,w2,w3,w1],[w273,w0,w3,w1,w63,w4],[w55,w161,w0,w3,w1,w4],[w55,w76,w3,w1,w4],[w55,w0,w2,w3,w160,w4],[w55,w0,w2,w3,w73,w4],[w225,w0,w3,w1,w4,w25],[w128,w0,w2,w3,w274,w4],[w128,w0,w3,w63,w4],[w125,w59,w0,w2,w1,w4],[w125,w77,w0,w2,w3,w1],[w125,w0,w2,w3,w1,w28],[w125,w0,w2,w3,w26,w4],[w129,w0,w2,w184,w3,w4],[w185,w76,w2,w3,w4],[w185,w0,w2,w29,w3,w4],[w126,w0,w2,w29,w3,w4],[w214,w0,w2,w3,w1,w4],[0xffff0000ffff00,w0,w2,w3,w4],[w275,w0,w2,w3,w1,w4],[w72,w164,w3,w1,w4],[w72,w0,w3,w83,w1,w4],[w72,w2,w24,w3,w31,w4],[w72,w2,w24,w48,w1,w4],[w72,w2,w3,w83,w1,w4],[w72,w2,w3,w1,w4,w28],[w72,w2,w1,w4,w25],[w72,w3,w83,w1,w4],[0xc0cfcfc0c0cfcfc,w0,w2,w3,w1,w4],[w164,w0,w3,w15,w4],[w164,w0,w3,w1,w4,w25],[w91,w0,w2,w1,w4,w143],[w276,w0,w2,w3,w1,w28],[w65,w0,w2,w106,w1,w4],[w65,w0,w2,w3,w1,w120],[w161,w0,w2,w3,w15,w1],[w277,w0,w2,w3,w1,w4],[w226,w0,w2,w3,w1],[w226,w0,w2,w3,w1,w4],[w226,w0,w2,w1,w4],[0xff00ff00ff00ff0,w0,w2,w3,w4],[w278,w0,w2,w3,w26,w4],[w215,w0,w2,w3,w1,w4],[w77,w0,w2,w184,w3,w1],[0x3333cccc3333cccc,w0,w3,w1,w4],[w279,w0,w2,w3,w1,w4],[0x3c3c3c3c3c3c3c3c,w0,w3,w1,w4],[w54,w0,w2,w3,w73,w4],[w54,w0,w227,w3,w1,w4],[w54,w0,w280,w3,w1,w4],[w54,w0,w3,w228,w1,w4],[w54,w0,w3,w90,w4,w28],[w54,w2,w3,w105,w4],[w54,w2,w3,w229,w1,w4],[w102,w2,w24,w3,w4],[w102,w2,w29,w3,w1,w4],[w102,w3,w48,w1,w4],[w102,w3,w1,w4,w28],[w186,w2,w29,w3,w1,w4],[w186,w2,w3,w90,w4],[0x5555aaaa5555aaaa,w2,w3,w1,w4],[0x5a5a5a5a5a5a5a5a,w2,w3,w1,w4],[w187,w0,w3,w15,w4],[w187,w0,w3,w1,w4,w25],[w165,w2,w188,w3,w1,w4],[w165,w2,w3,w1,w4,w143],[w230,w0,w2,w1,w4,w25],[w113,w2,w29,w3,w1,w4],[w76,w0,w2,w3,w90,w4],[w76,w2,w24,w3,w1,w4],[w76,w2,w29,w3,w1,w4],[w76,w2,w3,w15,w1,w4],[w76,w2,w3,w90,w4],[w76,w3,w1,w31,w4],[w0,0xaaaaf0f0aaaaf0f0,w2,w3,w1,w4],[w0,w281,w2,w1,w4,w25],[w0,w2,w24,w1,w4,w143],[w0,w2,w282,w3,w26,w4],[w0,w2,w106,w15,w4],[w0,w2,w106,w1,w4,w25],[w0,w2,w283,w1,w4,w25],[w0,w2,w29,w3,w1,w120],[w0,w2,w29,w3,w1,w284],[w0,w2,w29,w3,w1,w166],[w0,w2,w29,w3,w285,w4],[w0,w2,w29,w3,w222,w4],[w0,w2,w29,w3,w223,w4],[w0,w2,w29,w142,w1,w4],[w0,w2,w29,w286,w1,w4],[w0,w2,w184,w3,w1,w28],[w0,w2,0xf0f0aaaaf0f0aaaa,w3,w1,w4],[w0,w2,w3,w224,w15,w1],[w0,w2,w3,0xfafa0a0afafa0a0a,w1,w4],[w0,w2,w3,0xfcfc0c0cfcfc0c0c,w1,w4],[w0,w2,w3,w160,w1,w28],[w0,w2,w3,w160,w26,w4],[w0,w2,w3,w73,w26,w4],[w0,w2,w3,w1,w127,w25],[w0,w2,w3,w1,w130,w25],[w0,w2,w105,w4,w25],[w0,w2,w229,w1,w25],[w0,w287,w24,w3,w4],[w0,w24,w3,w83,w26,w4],[w0,w24,w3,w63,w4],[w0,w3,w15,w26,w63,w4],[w0,w3,w90,w63,w4],[w163,w2,w188,w3,w1,w4],[w163,w2,w3,w1,w4,w143],[w2,w3,w167,w15,w4],[w2,w3,w167,w1,w4,w25],[w3,w167,w83,w1,w4],[w21,w275,w0,w2,w1,w4],[w21,w279,w0,w2,w3,w1],[0xf0fc0000f0fc,w0,w2,w142,w1,w4],[0xfccc0000fccc,w0,w3,w83,w1,w4],[0xaaf0fa00aaf0fa,w0,w2,w3,w1,w4],[w256,w0,w2,w3,w15,w4],[0xc0f0f000c0f0f0,w0,w2,w3,w1,w127],[w140,w0,w2,w3,w73,w4],[w140,w0,w3,w73,w4],[w140,w0,w3,w73,w4,w25],[w140,w0,w3,w1,w4,w25],[0xcc88cc00cc88cc,w0,w3,w141,w4],[w257,w0,w2,w3,w1,w4],[0xfcfcfc00fcfcfc,w0,w2,w3,w1,w4],[w214,w0,w2,w3,w1,w25],[0x8cc08cc08cc08cc,w0,w3,w105,w4],[w258,w0,w2,w3,w1,w4],[w259,w2,w106,w1,w4],[0xf0affaa0f0affaa,w0,w2,w3,w1,w4],[0xf0cffcc0f0cffcc,w0,w2,w3,w1,w4],[0xf0f000c0f0f000c,w0,w2,w3,w1,w120],[w277,w0,w2,w29,w3,w1],[w261,w0,w2,w24,w3,w4],[0xfcf00000fcf0000,w0,w2,w106,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Znw : Zr true ZM 5 Zhd := Zj (nl := 35) (nx := ZjP) (Zb ZbF 459 [0xc610e4374e32243,0xb41c36b31237b1bb,0x58c557c22c238b32,0xc30e43e94cbab9c5,0x3bdb83b0e2a23e9a,0x21ea05b141b4b3b2,0xe2992e41e29bc008,0x53b422a3c2cc2993,0xe0eb04240e50e49c,0x10e0b9b33dc44fb1,0x1b1b221e0111e945,0x6b2b2baa242460e2,0x1e27b2b338b31322,0xe1b1249b4c9b2233,0x2753bb70b0cb0e02,0x45c4db22e90e5423,0x1b32440e3004e9db,0xeb0eb0ec4b31e25e,0xba0e21ea826b1d6,0x440e20e410e24b0b,0x450e45c4545540e5,0x31b0e382d665b653,0x30e8ec880e37b31b,0x138b30e40e3fb344,0xe14c2e3fb431e13,0xe5442299111e94e3,0x331363d5b3245540,0xe30ee0f995b3cb1,0x1e4ac541e54550e1,0xbb114245455a40e5,0xe2335534e2334242,0xb221e90e20e00e30,0xe36c21e32e533224,0x280e520e50022441,0x5d3354d327536c32,0x1e020e1b455450e2,0xe032e1b53c440c11,0xc110e50e82c32e20,0x5dc384855f]) ZaP ZjO ZjQ rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def Zhe : List (List Nat) := [[w262,w0,w2,w3,w1,w4],[w215,w0,w2,w1,w4,w25],[w213,w0,w2,w3,w1,w4],[0x3030baba3030baba,w0,w2,w3,w1,w4],[0x4444f4f44444f4f4,w0,w2,w3,w1,w4],[0x4f4f44444f4f4444,w0,w2,w3,w1,w4],[w288,w3,w15,w1,w63,w4],[w288,w3,w1,w63,w4],[0x5f5f4c4c5f5f4c4c,w0,w2,w3,w1,w4],[0x8888f8f88888f8f8,w0,w2,w3,w1,w4],[0xa888a888a888a888,w0,w3,w83,w1,w4],[w159,w0,w3,w1,w63,w4],[w159,w2,w3,w15,w1,w4],[w159,w3,w15,w1,w63,w4],[w159,w3,w1,w63,w4],[w0,0xaaffa0f0aaffa0f0,w2,w3,w1,w4],[w0,0xb3b3a0a0b3b3a0a0,w2,w3,w1,w4],[w0,0xbaba3030baba3030,w2,w3,w1,w4],[w0,0xbbbb8888bbbb8888,w3,w1,w4,w28],[w0,0xbbbbb0b0bbbbb0b0,w2,w3,w1,w4],[w0,w2,0xf000faaaf000faaa,w3,w1,w4],[w0,w2,w106,w1,w4,w260],[w0,w2,0xf0a0ffaaf0a0ffaa,w3,w1,w4],[w0,w2,w29,w3,0xff0affaaff0affaa,w4],[w0,w2,0xf0f000c0f0f000c0,w3,w1,w120],[w0,w2,w3,0xf0fa00aaf0fa00aa,w1,w4],[w0,w2,w3,0xf0fc00ccf0fc00cc,w1,w4],[w0,w2,w3,0xf100f100f100f100,w4],[w0,w2,w3,0xf300f000f300f000,w4],[w0,w2,w3,0xf4f44444f4f44444,w1,w4],[w0,w2,w3,w289,w4],[w0,w2,w3,0xf8f88888f8f88888,w1,w4],[w0,w2,w3,0xfcfc00fcfcfc00fc,w1,w4],[w0,w2,w3,w15,0xffcc00ccffcc00cc,w4],[w0,w2,w3,0xff004400ff004400,w4],[w0,w2,w3,0xff005000ff005000,w4],[w0,w2,w3,w141,w180,w4],[w0,w2,w3,0xff00c000ff00c000,w4],[w0,w2,w3,0xff00cf00ff00cf00,w4],[w0,w2,w3,w73,0xffaafaaaffaafaaa,w4],[w0,w2,w3,0xff00fc00ff00fc00,w4],[w0,w2,w3,w1,0xff0a0a0aff0a0a0a,w4],[w0,w2,w3,w1,w127,0xfff3f0f0fff3f0f0],[w0,w2,w3,w1,w263,w4],[w0,w2,w3,w1,0xffaa0f0affaa0f0a,w4],[w0,w2,w3,w1,0xffaaf0a0ffaaf0a0,w4],[w0,w2,w3,w1,0xffcc0f0cffcc0f0c,w4],[w0,w2,0xf0fc0000f0fc0000,w142,w1,w4],[w0,w2,w289,w182,w4],[w0,0xccccfcccccccfccc,w3,w1,w4],[w0,0xcfcccccccfcccccc,w3,w1,w4],[w0,w3,w105,w290,w4],[w0,w3,0xfcccccccfccccccc,w1,w4],[w0,w3,0xfcecfcecfcecfcec,w1,w4],[w0,w3,w290,w1,w4],[w0,w3,w141,w180,w4],[w0,w3,w73,w291,w4],[w0,w3,w1,w180,w4],[w0,w3,w1,w291,w4],[w0,w3,w1,0xffeeccccffeecccc,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Znx : Zr true ZM 5 Zhe := Zj (nl := 35) (nx := ZjP) (Zb ZbF 113 [0xbc1c32e062cc7c11,0xab0300e15e30e011,0xe1524991e300ab0,0x223311455fc88100,0x5aa0e020e30e20e3,0x1e20061e20e4222e,0x20e031318c0e5423,0x22e3221e3221e00e,0xe31b0e56de0f4e32,0x1fe321]) ZaP ZjO ZjQ rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def Zgs : List (List Nat) := (Zhd ++ Zhe)
set_option maxRecDepth 16384 in
lemma ZjR : Zr true ZM 5 Zgs := (Zcn Znw Znx)
def ZjS := Zf Zgs
set_option maxRecDepth 16384 in
lemma ZjT : 280 = Zgs.length := rfl
set_option maxRecDepth 16384 in
def Zhf : List (List Nat) := [[w21,w0,w2,w29,w1,w4],[w21,w0,w2,w3,w1,w25],[w78,w0,w2,w3,w15,w4],[w91,w0,w2,w24,w3,w4],[w65,w0,w2,w29,w3,w1],[w65,w0,w2,w1,w4,w25],[w86,w0,w3,w48,w1,w4],[w77,w0,w3,w1,w4,w28],[0xf0000000f00,w0,w2,w3,w1,w4],[0x303000003030,w0,w2,w3,w1,w4],[0x330000003300,w0,w2,w3,w1,w4],[0xf0000000f000,w0,w2,w3,w1,w4],[0x300030003000300,w0,w2,w3,w1,w4],[0x303000003030000,w0,w2,w3,w1,w4],[0xf0000000f000000,w0,w2,w3,w1,w4],[0x3000300030003000,w0,w2,w3,w1,w4],[0x3030000030300000,w0,w2,w3,w1,w4],[0x3300000033000000,w0,w2,w3,w1,w4],[w0,w2,w216,w3,w1,w4],[w0,w2,w3,w1,w4,0xfffffcfcfffffcfc],[w112,w86,w0,w2,w3,w1,w4],[w112,w77,w0,w2,w3,w1,w4],[w112,w131,w2,w3,w1,w4],[w112,w0,w2,w24,w3,w1,w4],[w112,w0,w2,w29,w3,w1,w4],[w112,w0,w2,w3,w15,w1,w4],[w189,w65,w0,w2,w3,w1,w4],[w189,w77,w0,w3,w1,w4],[w189,w0,w2,w29,w3,w1,w4],[w21,w179,w0,w2,w3,w1,w4],[w21,w55,w0,w2,w3,w1,w4],[w21,w129,w0,w2,w3,w1,w4],[w21,w59,w0,w2,w3,w1,w4],[w21,w59,w0,w2,w1,w4],[w21,w190,w0,w2,w3,w1,w4],[w21,w91,w0,w2,w1,w4],[w21,w65,w0,w2,w3,w1],[w21,w65,w0,w2,w3,w1,w4],[w21,w65,w0,w2,w1,w4],[w21,w231,w0,w2,w3,w1,w4],[w21,w77,w0,w2,w3,w1],[w21,w77,w0,w2,w3,w1,w4],[w21,w54,w0,w2,w3,w1,w4],[w21,w131,w0,w2,w3,w1,w4],[w21,w19,w0,w2,w3,w1,w4],[w21,w121,w0,w2,w1,w4],[w21,w52,w0,w2,w3,w1,w4],[w21,w0,w8,w2,w3,w1,w4],[w21,w0,w2,w22,w3,w1,w4],[w21,w0,w2,w24,w1,w4],[w21,w0,w2,w3,w191,w1,w4],[w21,w0,w2,w3,w48,w1,w4],[w21,w0,w2,w3,w1,w26,w4],[w21,w0,w2,w3,w1,w31,w4],[w21,w0,w2,w3,w1,w4],[w21,w0,w2,w3,w1,w28],[w78,w129,w0,w2,w3,w4],[w78,w59,w0,w2,w3,w1,w4],[w78,w65,w0,w2,w3,w1],[w78,w77,w0,w2,w3,w1],[w78,w0,w2,w3,w48,w1,w4],[w78,w0,w2,w3,w1,w4],[w78,w0,w2,w3,w1,w28],[w78,w0,w2,w3,w1,w25],[w179,w0,w2,w29,w3,w1,w4],[w55,w65,w0,w2,w3,w1,w4],[w55,w0,w2,w29,w3,w1,w4],[w55,w0,w2,w3,w15,w4],[w55,w0,w2,w3,w1,w4,w25],[w55,w0,w3,w48,w1,w4],[w55,w0,w3,w1,w4,w28],[w128,w91,w0,w2,w3,w4],[w128,w65,w0,w2,w3,w1,w4],[w128,w0,w2,w3,w15,w4],[w128,w0,w2,w3,w1,w4,w25],[w129,w0,w2,w24,w3,w4],[w129,w0,w2,w3,w1,w4,w25],[w59,w54,w2,w3,w1,w4],[w59,w292,w2,w3,w1,w4],[w59,w0,w2,w24,w3,w1,w4],[w59,w0,w2,w29,w3,w1,w4],[w59,w0,w2,w3,w15,w1,w4],[w59,w0,w2,w1,w4,w25],[w59,w2,w3,w1,w26,w4],[w190,w86,w0,w3,w1,w4],[w190,w0,w2,w29,w3,w1,w4],[w91,w86,w0,w2,w1,w4],[w91,w0,w2,w3,w1,w4],[w91,w0,w2,w48,w1,w4],[w91,w0,w2,w1,w4,w25],[w65,w54,w0,w2,w3,w1,w4],[w65,w0,w2,w3,w15,w1],[w65,w0,w2,w3,w1,w26,w4],[w65,w0,w2,w3,w1,w4],[w65,w0,w2,w3,w1,w4,w16],[w231,w0,w2,w29,w3,w1,w4],[w86,w52,w0,w2,w3,w1,w4],[w86,w0,w2,w24,w1,w4],[w86,w0,w2,w3,w1,w4],[w293,w0,w2,w24,w3,w4],[w77,w121,w0,w2,w3,w1,w4],[w77,w0,w2,w29,w3,w1],[w77,w0,w2,w3,w15,w1],[w77,w0,w2,w3,w1,w4],[w54,w52,w2,w3,w1,w4],[w54,w0,w2,w29,w3,w1,w4],[w54,w0,w2,w3,w1,w4,w25],[w54,w0,w3,w48,w1,w4],[w54,w0,w3,w1,w4,w28],[w168,w0,w2,w24,w3,w4],[w168,w0,w2,w3,w15,w4],[w168,w0,w2,w3,w1,w4,w25],[w131,w0,w2,w3,w1,w4,w25],[w19,w0,w2,w29,w3,w1,w4],[w121,w0,w2,w3,w1,w4,w28],[w121,w0,w2,w1,w4,w25],[w121,w2,w3,w191,w1,w4],[w52,w0,w2,w3,w1,w4,w28],[w52,w2,w3,w1,w4,w16],[w0,w132,w3,w48,w1,w4],[w0,w74,w2,w3,w15,w4],[w0,w74,w2,w3,w1,w4,w25],[w0,w8,w2,w3,w1,w4,w25],[w0,w8,w3,w1,w4,w28],[w0,w2,w22,w29,w3,w1,w4],[w0,w2,w24,w3,w48,w1,w4],[w0,w2,w24,w3,w15,w4],[w0,w2,w24,w3,w1,w4],[w0,w2,w24,w3,w1,w4,w28],[w0,w2,w24,w3,w1,w4,w25],[w0,w2,w24,w3,w26,w4],[w0,w2,w24,w3,w31,w4],[w0,w2,w24,w3,w144,w4],[w0,w2,w24,w48,w1,w4],[w0,w2,w24,w1,w4,w25],[w0,w2,w29,w3,w191,w1,w4],[w0,w2,w29,w3,w48,w1,w4],[w0,w2,w29,w3,w1,w26,w4],[w0,w2,w29,w3,w1,w31,w4],[w0,w2,w29,w3,w1,w4],[w0,w2,w29,w3,w1,w4,w16],[w0,w2,w29,w3,w1,w4,w28],[w0,w2,w29,w3,w1,w4,w25],[w0,w2,w29,w3,w1,w28],[w0,w2,w29,w3,w1,w25],[w0,w2,w29,w1,w4,w25],[w0,w2,w3,w48,w15,w1,w4],[w0,w2,w3,w48,w1,w4],[w0,w2,w3,w15,w1,w4],[w0,w2,w3,w15,w1,w4,w28],[w0,w2,w3,w15,w1,w4,w25],[w0,w2,w3,w15,w1,w28],[w0,w2,w3,w15,w1,w25],[w0,w2,w3,w15,w26,w4],[w0,w2,w3,w15,w4,w38],[w0,w2,w3,w1,w26,w4,w25],[w0,w2,w3,w1,w4,w28],[w0,w2,w3,w1,w4,w25],[w0,w22,w3,w48,w1,w4],[w0,w22,w3,w1,w4,w28],[w0,w3,w48,w1,w31,w4],[w0,w3,w1,w31,w4,w28],[0xeeee0000eeee,w0,w2,w3,w1,w4],[w21,0xaaaa0a0aaaaa0a0a,w0,w2,w3,w1,w4],[w21,w0,0xaaaafafaaaaafafa,w2,w3,w1,w4],[w21,w0,w294,w2,w3,w1,w4],[w21,w0,w2,w227,w3,w1,w4],[0xfafa0000fafa,w0,w2,w3,w1,w4],[w101,w0,w2,w3,w48,w1,w4],[w101,w0,w2,w3,w1,w4],[w78,0xaaaa00aaaaaa00aa,w0,w2,w3,w1,w4],[w78,w0,w2,w295,w3,w1,w4],[w272,w0,w2,w3,w1,w4],[0xffcc0000ffcc,w0,w2,w3,w1,w4],[0xfff00000fff0,w0,w2,w3,w1,w4],[w273,w0,w2,w3,w15,w1,w4],[w225,w0,w3,w15,w1,w4],[w225,w0,w3,w1,w4],[w125,w0,w2,w3,w1,w4],[w185,w0,w2,w3,w4],[w185,w0,w2,w3,w4,w28],[w126,w0,w2,w3,w1,w4,w25],[w126,w0,w2,w3,w4],[w126,w0,w2,w3,w4,w25],[0xa0aaaaa0a0aaaaa,w0,w2,w29,w3,w1,w4],[w72,w0,w2,w24,w3,w1,w4],[w72,w2,w24,w3,w1,w4],[w72,w2,w3,w1,w4],[0xc0ccccc0c0ccccc,w0,w2,w29,w3,w1,w4],[w164,w0,w24,w3,w1,w4],[w164,w0,w3,w1,w4],[w264,w0,w2,w3,w1,w4],[w276,w0,w2,w3,w1,w4],[w265,w0,w2,w3,w1,w4],[w266,w0,w2,w3,w1,w4],[0xf0f0a0a0f0f0a0a,w0,w2,w3,w1,w4],[w161,w0,w2,w3,w1,w4],[0xf0f0f000f0f0f00,w0,w2,w3,w1,w4],[w278,w0,w2,w3,w1,w4],[w86,w165,w0,w2,w3,w1,w4],[w86,w165,w2,w3,w1,w4],[w86,w0,w2,w188,w3,w1,w4],[w86,w0,w2,w3,w1,w4,w143],[w86,w163,w2,w3,w1,w4],[0x3030f0f03030f0f0,w0,w2,w3,w1,w4],[0x30f030f030f030f0,w0,w2,w3,w1,w4],[w77,0x8888aaaa8888aaaa,w0,w2,w3,w1,w4],[0x3333303033333030,w0,w2,w3,w1,w4],[0x33ff000033ff0000,w0,w2,w3,w1,w4],[0x3f3f00003f3f0000,w0,w2,w3,w1,w4],[w267,w0,w3,w1,w4],[0x4c4c4c4c4c4c4c4c,w0,w3,w1,w4],[0x5050f0f05050f0f0,w0,w2,w3,w1,w4],[0x5500ff005500ff00,w0,w2,w3,w1,w4],[w102,w2,w3,w1,w4],[w186,w2,w3,w1,w4],[w186,w2,w3,w1,w4,w28],[0x5f005f005f005f00,w0,w2,w3,w1,w4],[0x5f5f00005f5f0000,w0,w2,w3,w1,w4],[0x7070707070707070,w0,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zny : Zr true ZM 6 Zhf := Zj (nl := 280) (nx := ZjS) (Zb ZbF 2509 [0x52e272b2b7710b0b,0xe00e30e530ea132e,0x840e527220e41e51,0x2244333e21e40e38,0x1e20ea1e533120e3,0x43e3cd130e70e213,0xa111e91e36e0552e,0x30e133224b23e32e,0x577b9f550e43e366,0x1e43b44e36632e05,0x22c9f3226620e122,0x32ea20e52772e511,0x33e21e32ea45e21e,0x2e510e3d9f33ea22,0x55b336632e023322,0x2e36630e1330e22e,0xe44e56b331e02e2,0x23229b1626121233,0xb21e5228b3121e9f,0x33e911ea61ea0e20,0xf67741e9f9f1e91e,0x1620061540b3360a,0x1af61e20e70e0f0f,0x87f77f101f612426,0x31f2121f111f2882,0x6880b2af4333e033,0x4990b3af12b0b41f,0xfab71f70b61f51f4,0x5a1f91f20b5c7781,0x22e2b330e2b4af35,0xf332bbbcb2b22b1f,0x331e9550c75d1fc1,0x2e1f30b331e22b2b,0x302f2732f1f1e31e,0x35af31131e22b2b3,0x12f223db1e31e20e,0x2f122f61176af123,0xb3caebcb42f70b3,0xb2b52f761177af1,0x2baa0e2b0b0b110b,0x72f62fdbfb21e52e,0x1b111b1b0e32282f,0xe5440b0b9992f0b3,0xc0e24ca2f22b0e23,0x3a7f2b97f6e21c26,0xbb8af110bb7f4613,0x9af440b13b2f0b4c,0xf7e2f0b6c3d2fc2f,0x2b74e513316aafaa,0x7f73711e72e5332b,0x3ab1e3fbeb311e7c,0xf21e0f2f224e31c3,0xc246132baf33e203,0xf23e477990e50e22,0x32130e223f40e213,0x4e51e4611799caf3,0x7d7f710e722e50e4,0x76e51e933f4e95e0,0xaf470e51e2992c54,0xf43f331eaf16124d,0xe7f21faf1fc19253,0x8f54e07c192f7f0b,0x44cc1e8dd740bf40,0x4fcdc448c0e49cbc,0x91bf33128f718f34,0xe9ed0b2e1463fdc1,0xd26e04cc73f95e03,0xf9ab7c1183f9122f,0xf551e4ac1e98c493,0xc3fb3f33e01e0ba3,0xf71e52e053327d,0x7242e51e4d3f52e0,0x20f3222e0455210f,0x31e24e41e20e81e2,0x81e34e1b4225530f,0xe38830e1f3f3e3f,0x81e53e304faacb31,0xb238f97f136d6128,0x3132d6124232bf32,0x20e348f22ea4d14f,0x4d2ea1d3311e358f,0x540f261e832b332c,0x66bb1d0b0b86d115,0xe50e14e324f3382d,0x92e3250f268fa7f2,0x2e24e36113334f4e,0xe91e0315e30e22e3,0xe233435e20ea44f5,0x4f31b1b33bf15532,0x28d2e24422529915,0xbf11378f45e5fc1e,0x4e23e32ea64f28d4,0x5bf3131377f0e20b,0x4f0b4e42e9136163,0xe50e4990e00e0b7,0x70b4e40b660b2e14,0x4e34e01e40b0b0d7,0xbaa36bf3223e42e2,0x3226e3120e3db130,0x2993e40e288f9922,0x1e1224284f21e40e,0xb4430d0d333e44e3,0x331160f1b1b771e1,0x8f217bf119daa1e8,0x31a4f3ad194f6129,0xe14b4faa1638bf3,0xa2e0a43ea0e0a10b,0xd44339bf122e0c4f,0x44aaebad166bd119,0x61e2a8f1e00e4d4f,0x1e21e00e22e024e5,0x2e03e261e5e4f3e0,0x5f3f4f342e5000e2,0xf70f34552abf3310,0xbb8f0b1bbf182262,0x6cbf33613612c8f0,0x551ea0e22ea85fb1,0x4faa1e10e60b0baa,0xe282169d11310e50,0xf0e30e11e1bf0f12,0x3e23b0e52e01e424,0x55933140e5440e24,0x1f72e277114212f4,0x13a111b123131e73,0x22d8f280e34430b,0x8f23580f15f2420e,0x3e24b0e52290f22e,0x10b10b1e2a0f22e5,0x45b0b440ef8f60b6,0x5f12e20e09f3e27e,0xbf33278b313835f2,0xf3a19f4290f991cd,0x840e522c3f0b0b45,0x4e429f226d863d0e,0x224cb0f3355f9baa,0x40e375f1e865f0e8,0x3ebf0e42e3c0f30e,0xb0b880b0b226c3e,0x5f0e01e2a3f553e4,0x4c0f0e90e4990e08,0x2480f95f1e90e31e,0x99330e2b0fa5f2a2,0xec2e2a0f22fbf4e2,0x6133c1f391f0b0b4,0x3c5fb5f0cf11249b,0x1311610b1cf44231,0xe0d0b2e20e0b0e3,0x5f2721f3e5fd5f7a,0xe3ad306f220bf1ff,0x32cf16f8b77337c2,0x1e2e1f32e530ea2e,0x70e202f73e27aa33,0x223cf3280fcc130e,0x70d7e40e0b6e1994,0xe46b2422416120d7,0x28c13826f2e28e55,0x5581f2e236f34274,0x46f8b24e42e91e04,0x41e9447756f9990f,0x3e599dc1e5d0f4d5,0xe54cf0e520e5a0f,0xb2e439f1e82d845d,0xe45cf8dd0f5566f9,0xf2f1e25540e28871,0x9fd0f349fb0f1d22,0x671e1336cf769f45,0x43b70e46e32e42e1,0x30e70b221e33ea4e,0xe177474774b70e53,0x97cf7cf0e9666e30,0x61e323e90e176f0e,0x386f3e0111e92e36,0xe35b2e94e3c0f40e,0x6f30a6f1e01196f0,0x1e46b1e326e95e3b,0xb0e14e8553375e1,0xb0b0b60b0b2b2b0e,0x10e310b0b730e732,0x288338e022330b5e,0x110b1331b1b11633,0x96fc4f76f3324422,0xe213344f95f3373f,0xe455330b5e10e911,0x5e0447764f74e071,0x5e044334e455330b,0x6f1e2881e52e46e5,0x2e28e57e06b240c,0xb1162e2536f210fe,0xb440b775e51331b1,0xe584f46f566f14f0,0x5e9377f5f16fe022,0x46e35e0d6f30e03b,0x337b75d3ec557234,0xd7ec337706f16fe0,0x30e72e33ea4b37b5,0x22882b0e28cf1773,0x223d0e80e6f23d88,0x85f217f2007f2f6f,0xe21e50e23e565f0b,0xf1e055aa0b00fe61,0x2f0ba5fa1e522025,0x8e05b241e2332e2a,0x1e21e53e22e017f2,0x15f220b45f214fe0,0x9cf230e4337e11e4,0x1b11292f33e12773,0x2216f0e24e51331b,0xe1277223ce02e255,0x7223ce0b2f340e31,0x662be0e2f342e327,0x322443e32ea70ea2,0xe393f330ea230e1,0x1e41e2be033f56f7,0x33244331b1b112e2,0xe20b0e255f3e2442,0x327f1e52e32e1310,0x3737f79f551e337f,0xd3361323327f89f3,0x551e379f389f4e5c,0xbe0225e020b33be0,0xa110e31453e42772,0x771ea1771e92e30e,0xe4553325e1993399,0x1e54e42e35e11e54,0xfe12e282fa20efe0,0x61e4a0ba2e57e602,0xea772e50ea3311e,0x20e54e04e55e01e2,0xe4a6f6e186f02fe1,0x43d2f3c5f1e475f1,0x1e8377e5f0efe01e,0x7f1e96e32e0630e1,0xe20b0b64e201fe04,0x2112332113311e61,0xe463ea0e20b2264e,0xa0b1e42ea770b7]) ZaP ZjR ZjT rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def Zhg : List (List Nat) := [[w268,w0,w2,w3,w1,w4],[w187,w0,w3,w1,w4],[w165,w2,w3,w1,w4],[w218,w0,w2,w3,w1,w4],[w218,w0,w2,w1,w4],[w230,w0,w2,w3,w1,w4],[w113,w2,w3,w1,w4],[w76,w0,w2,w3,w1,w4,w28],[w76,w2,w3,w1,w4],[w76,w2,w3,w1,w4,w28],[w0,0xaaff0000aaff0000,w2,w3,w1,w4],[w0,0xafaf0000afaf0000,w2,w3,w1,w4],[w0,w281,w2,w3,w1,w4],[w0,w269,w2,w3,w1,w4],[w0,0xc0c0f0f0c0c0f0f0,w2,w3,w1,w4],[w0,0xcc00ff00cc00ff00,w2,w3,w1,w4],[w0,w2,0xcccceeeecccceeee,w3,w1,w4],[w0,w2,w227,w3,w1,w4],[w0,w2,w295,w3,w1,w4],[w0,w2,0xcececececececece,w3,w1,w4],[w0,w2,0xcf00cf00cf00cf00,w3,w1,w4],[w0,w2,0xcfcccfcccfcccfcc,w3,w1,w4],[w0,w2,w188,w3,w1,w4],[w0,w2,w280,w3,w1,w4],[w0,w2,0xe0e0e0e0e0e0e0e0,w3,w1,w4],[w0,w2,w296,w3,w1,w4],[w0,w2,w133,w3,w1,w4],[w0,w2,w162,w3,w1,w4],[w0,w2,w24,w3,w83,w1,w4],[w0,w2,w219,w3,w1,w4],[w0,w2,w219,w1,w4],[w0,w2,w282,w3,w1,w4],[w0,w2,w106,w3,w1,w4],[w0,w2,w106,w1,w4],[w0,w2,0xf050f050f050f050,w3,w1,w4],[w0,w2,w283,w3,w1,w4],[w0,w2,0xf0c0f0c0f0c0f0c0,w3,w1,w4],[w0,w2,w29,w3,0xfafaaaaafafaaaaa,w1,w4],[w0,w2,w29,w3,w228,w1,w4],[w0,w2,w184,w3,w1,w4],[w0,w2,0xf0f03030f0f03030,w3,w1,w4],[w0,w2,0xf0f05050f0f05050,w3,w1,w4],[w0,w2,0xf0f0a0a0f0f0a0a0,w3,w1,w4],[w0,w2,0xf0f0c0c0f0f0c0c0,w3,w1,w4],[w0,w2,w32,w3,w1,w4],[w0,w2,w3,0xf0f0fafaf0f0fafa,w1,w4],[w0,w2,w3,0xf0f0fcfcf0f0fcfc,w1,w4],[w0,w2,w3,0xf0f0fff0f0f0fff0,w1,w4],[w0,w2,w3,w270,w1,w4],[w0,w2,w3,w142,w1,w4],[w0,w2,w3,w274,w1,w4],[w0,w2,w3,w181,w1,w4],[w0,w2,w3,0xf300f300f300f300,w4],[w0,w2,w3,w217,w1],[w0,w2,w3,w217,w1,w4],[w0,w2,w3,w224,w1,w4],[w0,w2,w3,w271,w1,w4],[w0,w2,w3,w105,w1,w4],[w0,w2,w3,w105,w4],[w0,w2,w3,0xf5f0f5f0f5f0f5f0,w1,w4],[w0,w2,w3,w229,w1,w4],[w0,w2,w3,w182,w1,w4],[w0,w2,w3,w286,w1,w4],[w0,w2,w3,0xfafa0000fafa0000,w1,w4],[w0,w2,w3,0xfafaf0f0fafaf0f0,w1,w4],[w0,w2,w3,0xfc00fc00fc00fc00,w1,w4],[w0,w2,w3,w83,w1,w4],[w0,w2,w3,0xfcf0fcf0fcf0fcf0,w1,w4],[w0,w2,w3,w297,w48,w1,w4],[w0,w2,w3,w297,w1,w4],[w0,w2,w3,w228,w1,w4],[w0,w2,w3,0xfcfcf0f0fcfcf0f0,w1,w4],[w0,w2,w3,w15,w1,w63,w4],[w0,w2,w3,w160,w1,w4],[w0,w2,w3,w141,w1,w4],[w0,w2,w3,w141,w4],[w0,w2,w3,w90,w1,w4],[w0,w2,w3,w90,w4],[w0,w2,w3,w90,w4,w28],[w0,w2,w3,w73,w1,w4],[w0,w2,w3,w73,w1,w4,w25],[w0,w2,w3,w73,w4],[w0,w2,w3,w73,w4,w25],[w0,w2,w3,w1,w221],[w0,w2,w3,w1,w221,w4],[w0,w2,w3,w1,w127],[w0,w2,w3,w1,w127,w4],[w0,w2,w3,w1,0xff550000ff550000,w4],[w0,w2,w3,w1,w130,w4],[w0,w2,w3,w1,w145,w4],[w0,w2,w3,w1,w63,w4],[w0,w2,w3,w1,w298,w4],[w0,w2,w3,w1,0xfff0f0f0fff0f0f0,w4],[w0,w2,w3,w1,w4,0xffff00aaffff00aa],[w0,w2,w3,w1,w4,w120],[w0,w2,w3,w1,w4,w183],[w0,w2,w3,w1,w4,0xffff0a0affff0a0a],[w0,w2,w3,w1,w4,w220],[w0,w2,w3,w1,w4,0xffff0f00ffff0f00],[w0,w2,w3,w1,w4,w143],[w0,w2,w3,w1,w4,w284],[w0,w2,w3,w1,w4,0xffff5050ffff5050],[w0,w2,w3,w1,w4,0xffff5500ffff5500],[w0,w2,w3,w1,w4,w166],[w0,w2,w3,w1,w4,0xffffa0a0ffffa0a0],[w0,w2,w3,w1,w4,0xffffc0c0ffffc0c0],[w0,w2,w3,w1,w4,0xffffcc00ffffcc00],[w0,w2,w3,w1,w4,0xfffff000fffff000],[w0,w2,w3,w1,w120],[w0,w2,w3,w1,w183],[w0,w2,w3,w1,w220],[w0,w2,w3,w285,w4],[w0,w2,w3,w222,w4],[w0,w2,w3,w223,w4],[w0,w2,w142,w1,w4],[w0,w2,w181,w1,w4],[w0,w2,w182,w1,w4],[w0,w287,w3,w1,w4],[w0,w296,w3,w1,w4],[w0,w162,w3,w1,w4],[w0,w24,w3,w83,w1,w4],[w0,w3,w83,w1,w4],[w0,w3,w15,w1,w63,w4],[w0,w3,w1,w63,w4],[w163,w2,w3,w1,w4],[w2,w24,w3,w167,w1,w4],[w2,w3,w167,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Znz : Zr true ZM 6 Zhg := Zj (nl := 280) (nx := ZjS) (Zb ZbF 1842 [0x20e13e255330b5e1,0x25f4f20efe04452f,0x2e01e3de61e4e4f2,0xce050530b32e5313,0x20b70f29e060baa,0x7214fe020b70f29e,0xefe085505f1e827,0xd31131e43c2f3b5f,0x1e300fe6057f133b,0x5f3770083f1b6f00,0x7726f377d5f3003,0x95e30e70e90e1bd3,0x32be1d6f1e967f1e,0x2ea7e11e583e2553,0xe0b11332e10e53e2,0xf1e40b0b27728e41,0x553322e124e10ba4,0xb3364442f2114e2,0x1e20e3772e54e30b,0xe35e6222e44e55e0,0x622f35e00e31b1b0,0x11e91e37992e3133,0x340e90e34e00e977,0x3e31e63e1b5e41e,0x2554e2be037726e,0x6e40e90e33e0630e,0xe313116160e3772,0x654f30e53e255331,0x1e32292e31313363,0x635e1990e31121e9,0x8e1b0b33772e56e3,0x721e92e3132e00e3,0x5331e21e1627e137,0x4e33e660f3e12e25,0x44f6f6e02e3132e0,0x7206fe031e4330e9,0xfe020b30f1e5227,0x78f1613e20b30f21,0x2330e24e50e31322,0x3e10b4e160b2e11e,0x8f2e527728e4ed0b,0xe1acf5e14543f0b1,0xccf0bbcf0bee4ed8,0x2ea0e62ea1e408f4,0xb2e10ba4aa7729e4,0x4dcf0b10e0b110b0,0xe045549f4427729e,0x3433772e56e35b33,0x116163310e26220b,0xb0e45e513fd7f313,0xfe003f55770b0e20,0xaa13e67744377202,0x662de07aa115e5a3,0x112e54e311336773,0x5e34ea7e2de00b33,0x7702fe0311224427,0x7223e31ea37721e4,0xe441f3de03442e57,0x1f3e7f04fe037721,0x1a2261237721e436,0x3f0e20b42420e313,0x420f4300fe08e23b,0xe57723e4335c321e,0xafe12e253212fe00,0xb32de14e4220c320,0x24e34ea8e20c3220,0x334433ecf20e3232,0x3de023f88f173311,0x2e63e037721e432f,0xe59e0fcf22e040f2,0x40f3e6e3f2e69e21,0xf1b321df321e34e6,0xf31e5221b3227e0d,0x31e5de02e2b1f548,0xe6f3f63772e560e5,0x3220b12120e31313,0x3c3206fe05e258f2,0x167762e8e01df233,0x37721e43b8f3e4be,0x6335e20e30b32be1,0x17722442e23e33e,0xe36e06e29e45b25e,0x37721e42e3432e42,0x1616337377202fe0,0x3e20e30b120e3131,0xe32292e3133694f3,0xe40e2de031121e91,0xc220e0cf0df37720,0x2b7f16120e42199b,0x7e522c7f51f22132,0x55e0921df27e02e2,0x1df55aa5de64e28e,0x223e0df1b721df41,0x27e02e2771e52277,0x1e04e29e5ac5e46b,0xe30077229955335,0xe5227722ac499f99,0x7f357fd4f32e2771,0xe30e70e947f30336,0xa59f226120e41e95,0xf322121a21df2322,0xe22e0df34e29e563,0xb4f33a7b33554551,0xe327722a711df2ea,0xdffd0df821df321,0x2e2771e52277220e,0x73221e31e0df33ea,0xfe077437b55330e,0x200fe02e20b10f21,0xfe18e20b10f220b3,0xdfa11df24e4fd08,0x1fd23e127e12e2ed,0xe271f28f220b320e,0xe15e40ea0b32be08,0xb32423e1b21df25,0x1e46b25e06e269f3,0xe05e40e30b3241e2,0xe29c1e41e33e0632,0x7e05e43b994e3431,0x3223e52e33ea4ce5,0x70baa9e04772e54b,0x53f77f7fde15e437,0x40e72e4dd743770b,0x70b7d770b00fe02e,0x2e40e72e400f7427,0x217720e3771333e6,0x37750f02fe033477,0x1331770ea7e43772,0x317766e27720e377,0x70e0b34f74f37713,0x70e1770e9770e537,0xe43770b798f6e10e,0x3ea9e14e4211df70,0x57e14e8311df70e8,0x112e63e264e2770e,0x3770b7c8f5e412e6,0x770e0b37713e65e4,0x43e37e1664770e53,0xe59e04e4511df30e,0x117723e43b4e2770,0x24b4e2770b0b2277,0xdf77801df0efe03e,0xb10fe01e4dd4ce0,0x12fe01e400f47d77,0x7f0efe01e437750f,0x338f0efe01e4a778,0x368f0efe01e43a1f,0x11df0efe01e43d1f,0xbfe01e43ad0df3f,0x2e4225c321e420f,0x3c321e8021df0dfe,0x321e8a8f0dfe02e2,0x31b1e91e3de62e25,0xe6959530b32e531b,0x1321e91e39e660f2,0xf203e272f3220021,0x1e529f207f2e6fa9,0x2233221e5993e244,0x2e033af0df0b330b,0x20b32e51e3201f02,0xf03e2bd0df320e92,0xf0dfdf0df239f2c6,0x5991e2bc21e48e56,0x3ef0dfbf0df2e033,0x8f2211f027f0df03,0x9f225322e3d3f44e,0xfe14432e29c0e99,0x1e830b30bce0cd0,0xe53e26827e0a9f20,0x19f206fe02288221,0x1e8d8f5e8220b]) ZaP ZjR ZjT rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def Zgt : List (List Nat) := (Zhf ++ Zhg)
set_option maxRecDepth 16384 in
lemma Zri : Zr true ZM 6 Zgt := (Zcn Zny Znz)
def Zrj := Zf Zgt
set_option maxRecDepth 16384 in
lemma Zrk : 347 = Zgt.length := rfl
set_option maxRecDepth 16384 in
def Zgu : List (List Nat) := [[w112,w0,w2,w3,w1,w4],[w189,w0,w2,w3,w1,w4],[w21,w0,w2,w3,w1,w4],[w78,w0,w2,w3,w1,w4],[w179,w0,w2,w3,w1,w4],[w55,w0,w2,w3,w1,w4],[w128,w0,w2,w3,w1,w4],[w129,w0,w2,w3,w1,w4],[w59,w0,w2,w3,w1,w4],[w190,w0,w2,w3,w1,w4],[w91,w0,w2,w3,w1,w4],[w65,w0,w2,w3,w1,w4],[w231,w0,w2,w3,w1,w4],[w86,w0,w2,w3,w1,w4],[w293,w0,w2,w3,w1,w4],[w77,w0,w2,w3,w1,w4],[w54,w0,w2,w3,w1,w4],[w292,w0,w2,w3,w1,w4],[w168,w0,w2,w3,w1,w4],[w131,w0,w2,w3,w1,w4],[w19,w0,w2,w3,w1,w4],[w121,w0,w2,w3,w1,w4],[w17,w0,w2,w3,w1,w4],[w52,w0,w2,w3,w1,w4],[w0,w132,w2,w3,w1,w4],[w0,w74,w2,w3,w1,w4],[w0,w8,w2,w3,w1,w4],[w0,w2,w22,w3,w1,w4],[w0,w2,w24,w3,w1,w4],[w0,w2,w29,w3,w1,w4],[w0,w2,w3,w191,w1,w4],[w0,w2,w3,w48,w1,w4],[w0,w2,w3,w15,w1,w4],[w0,w2,w3,w1,w26,w4],[w0,w2,w3,w1,w31,w4],[w0,w2,w3,w1,w144,w4],[w0,w2,w3,w1,w4,w16],[w0,w2,w3,w1,w4,w28],[w0,w2,w3,w1,w4,w25],[w0,w2,w3,w1,w4,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrl : Zr true ZM 7 Zgu := Zj (nl := 347) (nx := Zrj) (Zb ZbF 1633 [0x6cf0e610e66bf3e6,0x6f51df41e62bf0e6,0x64e1b31dfa31df1e,0xdc772e0fcaa17cbe,0x18778ca77bca88cc,0x6f7e4f9f0e19afbe,0xc77ec1e49c10fe02,0x8f10b118f60b1e4a,0xfbb0b5bff7f10b60,0x45eb0b75f3b0b149,0xf67f4b7931df540b,0xda0f0b90fad50f80,0xb0f55d10f551d2dd,0xf553d00f0b20f77,0xf70f7fd730f54dc,0x73b0b8d0e5d0f0b6,0x8626d775bd7d9d4b,0xb29bf68f44638f1e,0x5cb2f11df5eb244d,0x854e0f4f5b2711df,0x54a2f007722e840f,0x2e511f24b2f71e45,0xd1e45b201f25e2f7,0x11df0e4021dfbe0c,0x41df0e4d41df3e42,0xa82f03fe05e65e87,0x61dfc9fce11e4a5d,0x1df4e40bfcaf1e12,0xf641df1e1c51dfe4,0xf9e471f02fe1541d,0xd2f4d42f52f4e4a1,0x4c3f00fe01e4c2f4,0xf1e4d51dff41df4e,0x1f13fe0341df441d,0x61f441f0b32f0b4d,0x1df321df02fe01e4,0x2e4e01df7bf1e436,0xf21e4b1f0ffe0f4f,0xbf3e6cd2e4226d72,0x61df41e61e10e68,0xe6a21df921df1e6,0x2e6c21df0e6051df,0xe633f6644f3e673f,0x388c4f3132e01e34,0x876f31d2d96f395f,0x1df2e4e4fae1840f,0x151df1e1e9f2e416,0xe1dcffcf1e1e51df,0x33d364fbe423f06f,0xbcf3446a1e8631e4,0x24c3c3f6b22e4fb3,0xa1e0d9f2cb3251df,0x3383f300a820e82e,0xf0e46b22432e4c6f,0x632e28d551f324d1,0x31c38cf3136a131a,0xf243424c367f8b31,0xea63f33a75f7b2bb,0x21e32a14f22ab3f2,0x241f322ac322d2f3,0x36f2bd7d9d8b37b2,0x6611664e1201f22,0x84f14fe06611667e,0x1fd0df1631e03ad3,0x62afbd0df11c61df,0x46c30e1e4f9b3dbf,0xdfed0df0c31af51e,0xb1e14bf5cfbb3351,0x30e1fc146f2e0330,0xf0b3132e423f119b,0x4530b30bc6f0e566,0xc3e4fb0e46c9e045,0xe4d6f10fe0db0e45,0xe0df1e1632e25321,0x21df30c326fab362,0x1e45c3ef0df31c37,0x22e033f5f4e1abf2,0x11ab33e40e311dc1,0xf70f306f224429c,0xf6e1411f2281f226,0xf8e4cf0df0e1821d,0xf8e1df0df0e1451d,0xe165f3e191f5e873,0x90fe6f17f4e485f6,0x1df8e86ae11e463f,0x44f7e1bf0df0e155,0xe11e8a0ba0b06fe0,0xf0e1fbf2e1561df5,0x1df3e83bf0e1b21d,0xf10fe0af0df0e165,0x825f225a5f21e8f6,0x1461dfd21dfce11e,0xfe1667e86af0af1e,0xe220f07f2de07c01,0x4ccf0e1e21df6e12,0x8e1eaf0e1751df8e,0x1f9e44e11e6114e6,0xfdaf4e61e4a80fac,0xe17e0df11e6661d,0x1df0e62cf60e80e6,0xe634f3e1ebf0e685,0xf5f115f1e055aa19,0x585aa0f0b45fa2e5,0x8662e86688669e08,0xe62e25a214fe0668,0x4cf11e6761df9cf4,0xe6baf0e6031df0e6,0x1f1e61e1acf60e80,0x46faa11e643f7e69,0xfa228822116f2e0,0xf8e403f0bfe12e2b,0x453f113cf0e1951d,0xcfe11e430b30bde,0x3e41e0df0e1331df,0x1fe43af0e1a51df,0xfe11e456f22521f2,0x40e0df0e1731df0c,0xf25e4f1f7e1f2f7e,0xb6f09fe12e230fe1,0xe1801df1e162f6e1,0x78f0e1faf8e879f0,0xe01e8350f302f3e8,0xfe61dfd61df88621,0x4f80b8829fa8f658,0xcc82f6f8812f0e8c,0x861df231dfecf0e0,0x6c299f39f44961df,0xf4466f0b422fa3f4,0xe42413f4d6f4424,0x2b51df23c293f6b2,0x20e4b4f4ad0df2eb,0x22d0f0b54f31f26b,0xf02fc1fb1f0e255f,0x48f1511df6217f84,0xe3f5595f94f0b126,0xb9f122bcc5f2282f,0x4f0b0c21e8f631df,0x6f2252ff3f5564fd,0xed3b0b06f2ece5f8,0x3f7b289f242423c2,0xb0bf0f47fa6f1e5d,0xfe034f5e11e27b23,0xe83dd394f1e86614,0x13e898f0e1f21df6,0x31162ea65f11b6f1,0x31153f0e1a1a3e06,0x1f1a4f449b03f39b,0x422fa3f113313447,0xdf9300f3d4f83f34,0xdf431dffb31e4131,0xf1c387fc8f2c3531,0x576f851e04a2f404,0x8857f1e8677f8865,0x155404f008c8225f,0xfa61dfa41df831df,0x45c297f88f44b61d,0x5f37f44c2f4456f,0xf5c41df53c281f24,0x2261f4455f24c2a7,0x2f5b236f25b5f27f,0xf5e1445b235f2e49,0x1df2e412f12fe033,0xfd5fe3fd8f2e131,0x1df2e457f1e4b3f1,0xdfee811e7f0e184,0xe4a4f3e00cf4e86f,0x1df2e424f1e474fc,0x3c0f3f3f19f2e441,0x44b8f0e4941df5e4,0x5493f3e4b4f1bfe0,0x7f0e4b41df5e4353,0x5f0dfe043fbe144d,0xf2e1a11df114f77c,0x5f1162f1166ae8a9,0xf17716f2e03315f8,0x16311cbf7af67f0d,0x4f441e31cfce0df1,0xab311f1f0e4a1f17,0xf86f34413fabf2f3,0xb32c31bf33fd77e5,0xb2f7705f37f4af3b,0x31dfe31dfc31df99,0xe1c7fb7f44db344d,0x96f3345fae6f33a0,0xa07f77aa5fad5faa,0x2f321f1e31a63136,0x3132c313377e1f34,0x332f354f31f3e0df,0x34b7f0f47fa6f51f,0x77b5f27f8bd3f38b,0xf31df041df72fe2f,0xfcb343141df241df,0xe04bed728f69f459,0xaf2e48af227721ef,0x492f5e435f445]) ZaP Zri Zrk rfl (by decide +kernel)
def Zrm := Zf Zgu
set_option maxRecDepth 16384 in
lemma Zrn : 40 = Zgu.length := rfl
set_option maxRecDepth 16384 in
def Zgv : List (List Nat) := [[w0,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zro : Zr true ZM 8 Zgv := Zj (nl := 40) (nx := Zrm) (Zb ZbF 40 [0x5ccb4ddc0cfb9cfc,0x2c3b7dcc3c7b1d7c,0x4c8b3d8c1cbb6dbc,0xdb9b8dec6c4b9dac,0xab6bad2deb5bbd5d]) ZaP Zrl Zrn rfl (by decide +kernel)
def Zyj := Zf Zgv
set_option maxRecDepth 16384 in
lemma Zyk : 1 = Zgv.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpN : ZP true ZZ ZM 9 := Zt Zad Zro (by decide +kernel)

def stop_T : Nat := 3400129757445926604
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,10,14),(3,1,9),(4,14,30),(5,0,32)]
set_option maxHeartbeats 0 in
lemma stop_B : Zw stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma stop_s_0 : Zc true stop_R stop_T (17361641481138401520,9,[0,3,1,4,5],false) := Zn (w := 4) stop_B Zad ZpN (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_Z : List ZD := [(17361641481138401520,9,[0,3,1,4,5],false)]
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
def stop_t : ZI := (stop_C.map (ZL true stop_Z),[],[[]],[2,3,6,7,9,10,11,13,15,18,19,22,23,25,26,27,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,45,47,48,49,50,51,53,56,57,58,59,61],[0,1,4,5,8,12,14,16,17,20,21,24,28,44,46,52,54,55,60,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_tp : ZG true stop_R stop_T stop_t := ZC (Zu stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,8,64,128,512,1024,2048,8192,32768,262144,524288,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,35184372088832,140737488355328,281474976710656,562949953421312,1125899906842624,2251799813685248,9007199254740992,72057594037927936,144115188075855872,288230376151711744,576460752303423488,2305843009213693952]
def stop_QM : List Nat := [1,2,16,32,256,4096,16384,65536,131072,1048576,2097152,16777216,268435456,17592186044416,70368744177664,4503599627370496,18014398509481984,36028797018963968,1152921504606846976,4611686018427387904,9223372036854775808]
def stop_C16 := Zf stop_t.cuts
def stop_K16 := Zf (stop_t.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_cfg : ZH true stop_R stop_T stop_E stop_t 1 1 2097151 43 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,2251800887427584,18014407099420672,144115256795365376,549756076032,4398048608257,35184388866056,281475110928448,2251800887427584,18014407099420672,144115256795365376,549756076032,4398048608257]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,7]) stop_PM stop_QM stop_C16 stop_K16 := Zx stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def stop_d_9 : List (List Nat) := [[w0,w2,w3,w1,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_l_9 : Zr true stop_T 9 stop_d_9 := Zj (nl := 0) (nx := []) (Zb stop_P 2 [184288]) stop_cfg (Zs true stop_T 8) rfl rfl (by decide +kernel)
def stop_x_9 := Zf stop_d_9
set_option maxRecDepth 16384 in
lemma stop_n_9 : 1 = stop_d_9.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_L : ZP true stop_R stop_T 10 := Zt stop_B stop_l_9 (by decide +kernel)

def Zce : Nat := 12172289627275438316
def ZdH : List Nat := [0,1,2,3]
def ZpO : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
lemma ZdI : Zw Zce ZdH ZpO = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZpP : List ZD := []
lemma ZoN : ∀ p ∈ ZpP, Zc true ZdH Zce p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZwU : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zie : ZI := (ZwU.map (ZL true ZpP),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvj : ZG true ZdH Zce Zie := ZC (Zu ZoN (by decide +kernel)) (by decide +kernel)
def Zvk : List Nat := [4,8,32,64,128,2048,8192,32768]
def Zvl : List Nat := [1,2,16,256,512,1024,4096,16384]
def Zrp := Zf Zie.cuts
def Zrq := Zf (Zie.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrr : ZH true ZdH Zce ZpO Zie 0 0 255 8 8 256 72340172838076673 18446744073709551615 Zvk Zvl Zrp Zrq := Zx ZdI Zvj (by decide +kernel)
set_option maxRecDepth 16384 in
def ZwV : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zgw : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrs : Zr true Zce 3 Zgw := Zj (nl := 0) (nx := []) (Zb ZwV 0 []) Zrr (Zs true Zce 2) rfl rfl (by decide +kernel)
def Zyl := Zf Zgw
set_option maxRecDepth 16384 in
lemma Zym : 1 = Zgw.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZkC : ZP true ZdH Zce 4 := Zt ZdI Zrs (by decide +kernel)

def Zcf : Nat := 12460524401540771052
def ZdJ : List Nat := [0,1,2,3]
def ZpQ : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
lemma ZdK : Zw Zcf ZdJ ZpQ = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZpR : List ZD := []
lemma ZoO : ∀ p ∈ ZpR, Zc true ZdJ Zcf p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZwW : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zif : ZI := (ZwW.map (ZL true ZpR),[],[[]],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvm : ZG true ZdJ Zcf Zif := ZC (Zu ZoO (by decide +kernel)) (by decide +kernel)
def Zvn : List Nat := [4,8,32,64,128,1024,2048,8192,32768]
def Zvo : List Nat := [1,2,16,256,512,4096,16384]
def Zrt := Zf Zif.cuts
def Zru := Zf (Zif.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrv : ZH true ZdJ Zcf ZpQ Zif 0 0 127 9 7 128 72624976668147841 9223372036854775807 Zvn Zvo Zrt Zru := Zx ZdK Zvm (by decide +kernel)
set_option maxRecDepth 16384 in
def ZwX : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zgx : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrw : Zr true Zcf 3 Zgx := Zj (nl := 0) (nx := []) (Zb ZwX 0 []) Zrv (Zs true Zcf 2) rfl rfl (by decide +kernel)
def Zyn := Zf Zgx
set_option maxRecDepth 16384 in
lemma Zyo : 1 = Zgx.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZkD : ZP true ZdJ Zcf 4 := Zt ZdK Zrw (by decide +kernel)

def ZaV : Nat := 12154349995552468204
def ZbG : List Nat := [0,1,2,3,4]
def ZpS : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,18,26),(4,6,22)]
set_option maxHeartbeats 0 in
lemma ZcI : Zw ZaV ZbG ZpS = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zrx : Zc true ZbG ZaV (4278255360,4,[0,1,2,4],false) := Zn (w := 8) ZcI ZdI ZkC (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zry : Zc true ZbG ZaV (16711935,4,[0,1,2,4],false) := Zn (w := 0) ZcI ZdK ZkD (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zrz : Zc true ZbG ZaV (4294901760,4,[0,1,2,3],false) := Zn (w := 16) ZcI Zib ZpL (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZkE : List ZD := [(4278255360,4,[0,1,2,4],false),(16711935,4,[0,1,2,4],false),(4294901760,4,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoP : ∀ p ∈ ZkE, Zc true ZbG ZaV p := by
  intro p hp
  simp only [ZkE, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Zrx
  · exact Zry
  · exact Zrz
set_option maxRecDepth 16384 in
def ZwY : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
def Zig : ZI := (ZwY.map (ZL true ZkE),[],[[]],[2,3,5,6,7,10,11,13,14,15,18,19,21,23,27,29,31],[0,1,4,8,9,12,16,17,20,22,24,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvp : ZG true ZbG ZaV Zig := ZC (Zu ZoP (by decide +kernel)) (by decide +kernel)
def Zvq : List Nat := [4,8,32,64,128,1024,2048,8192,16384,32768,262144,524288,2097152,8388608,134217728,536870912,2147483648]
def Zvr : List Nat := [1,2,16,256,512,4096,65536,131072,1048576,4194304,16777216,33554432,67108864,268435456,1073741824]
def ZrA := Zf Zig.cuts
def ZrB := Zf (Zig.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjU : ZH true ZbG ZaV ZpS Zig 3 3 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) Zvq Zvr ZrA ZrB := Zx ZcI Zvp (by decide +kernel)
set_option maxRecDepth 16384 in
def ZpT : List (List Nat) := [[1,0,2,3,4]]
set_option maxRecDepth 16384 in
def Zgy : List (List Nat) := [[w131,w0,w2,w3,w1],[w0,w8,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrC : Zr true ZaV 4 Zgy := Zj (nl := 0) (nx := []) (Zb ZpT 0 []) ZjU (Zs true ZaV 3) rfl rfl (by decide +kernel)
def ZrD := Zf Zgy
set_option maxRecDepth 16384 in
lemma ZrE : 2 = Zgy.length := rfl
set_option maxRecDepth 16384 in
def Zgz : List (List Nat) := [[w0,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrF : Zr true ZaV 5 Zgz := Zj (nl := 2) (nx := ZrD) (Zb ZpT 12 [0x200124103201]) ZjU ZrC ZrE rfl (by decide +kernel)
def Zyp := Zf Zgz
set_option maxRecDepth 16384 in
lemma Zyq : 1 = Zgz.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwZ : ZP true ZbG ZaV 6 := Zt ZcI ZrF (by decide +kernel)

def Zbe : Nat := 3386195639074172670
def Zcg : List Nat := [0,1,2,3]
def ZpU : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
lemma Zch : Zw Zbe Zcg ZpU = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZrG : Zc true Zcg Zbe (21845,3,[1,2,3],false) := Zn (w := 0) Zch Zak Zan (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrH : Zc true Zcg Zbe (65280,3,[0,1,2],false) := Zn (w := 8) Zch Zak Zan (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZkF : List ZD := [(21845,3,[1,2,3],false),(65280,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoQ : ∀ p ∈ ZkF, Zc true Zcg Zbe p := by
  intro p hp
  simp only [ZkF, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ZrG
  · exact ZrH
set_option maxRecDepth 16384 in
def Zxa : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
set_option maxRecDepth 16384 in
def Zih : ZI := (Zxa.map (ZL true ZkF),[],[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvs : ZG true Zcg Zbe Zih := ZC (Zu ZoQ (by decide +kernel)) (by decide +kernel)
def Zvt : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192]
def Zvu : List Nat := [1,256,4096,16384,32768]
def ZrI := Zf Zih.cuts
def ZrJ := Zf (Zih.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjV : ZH true Zcg Zbe ZpU Zih 2 2 31 11 5 32 1162219258676257 36028797018963967 Zvt Zvu ZrI ZrJ := Zx Zch Zvs (by decide +kernel)
set_option maxRecDepth 16384 in
def ZpV : List (List Nat) := [[3,0,2,1]]
set_option maxRecDepth 16384 in
def ZgA : List (List Nat) := [[w0,w2,w24,w3],[w2,w22,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrK : Zr true Zbe 3 ZgA := Zj (nl := 0) (nx := []) (Zb ZpV 0 []) ZjV (Zs true Zbe 2) rfl rfl (by decide +kernel)
def ZrL := Zf ZgA
set_option maxRecDepth 16384 in
lemma ZrM : 2 = ZgA.length := rfl
set_option maxRecDepth 16384 in
def ZgB : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrN : Zr true Zbe 4 ZgB := Zj (nl := 2) (nx := ZrL) (Zb ZpV 4 [12816]) ZjV ZrK ZrM rfl (by decide +kernel)
def Zyr := Zf ZgB
set_option maxRecDepth 16384 in
lemma Zys : 1 = ZgB.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZkG : ZP true Zcg Zbe 5 := Zt Zch ZrN (by decide +kernel)

def Zam : Nat := 790663175404584952
def ZaJ : List Nat := [0,1,2,3,4]
def ZpW : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
lemma Zbf : Zw Zam ZaJ ZpW = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZrO : Zc true ZaJ Zam (4294901760,5,[0,1,2,3],false) := Zn (w := 16) Zbf Zjf Zuw (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrP : Zc true ZaJ Zam (858993459,5,[0,2,3,4],false) := Zn (w := 0) Zbf Zdi Zkp (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrQ : Zc true ZaJ Zam (2863311530,5,[1,2,3,4],false) := Zn (w := 1) Zbf Zgj Zoz (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrR : Zc true ZaJ Zam (286331153,3,[2,3,4],false) := Zn (w := 0) Zbf Zak Zan (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrS : Zc true ZaJ Zam (1145324612,3,[2,3,4],false) := Zn (w := 2) Zbf Zak Zan (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrT : Zc true ZaJ Zam (252645135,4,[0,3,1,4],false) := Zn (w := 0) Zbf ZdI ZkC (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrU : Zc true ZaJ Zam (3435973836,5,[0,2,3,4],false) := Zn (w := 2) Zbf Zch ZkG (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZkH : List ZD := [(4294901760,5,[0,1,2,3],false),(858993459,5,[0,2,3,4],false),(2863311530,5,[1,2,3,4],false),(286331153,3,[2,3,4],false),(1145324612,3,[2,3,4],false),(252645135,4,[0,3,1,4],false),(3435973836,5,[0,2,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoR : ∀ p ∈ ZkH, Zc true ZaJ Zam p := by
  intro p hp
  simp only [ZkH, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ZrO
  · exact ZrP
  · exact ZrQ
  · exact ZrR
  · exact ZrS
  · exact ZrT
  · exact ZrU
set_option maxRecDepth 16384 in
def Zxb : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[(2,0,2)]),(0,[]),(1,[]),(2,[]),(1,[(2,0,1)]),(3,[]),(4,[]),(5,[]),(6,[]),(1,[(0,2,3)]),(2,[(0,2,3)]),(6,[(0,2,3)])]
set_option maxRecDepth 16384 in
def Zii : ZI := (Zxb.map (ZL true ZkH),[],[[]],[3,4,5,6,7,8,9,10,11,12,13,14,15,19,20,21,22,23,25,27],[0,1,2,16,17,18,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvv : ZG true ZaJ Zam Zii := ZC (Zu ZoR (by decide +kernel)) (by decide +kernel)
def Zvw : List Nat := [8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,524288,1048576,2097152,4194304,8388608,33554432,134217728]
def Zvx : List Nat := [1,2,4,65536,131072,262144,16777216,67108864,268435456,536870912,1073741824,2147483648]
def ZrV := Zf Zii.cuts
def ZrW := Zf (Zii.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZcJ : ZH true ZaJ Zam ZpW Zii 13 13 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) Zvw Zvx ZrV ZrW := Zx Zbf Zvv (by decide +kernel)
set_option maxRecDepth 16384 in
def Zij : List (List Nat) := [[4,3,2,13,7,9,6,14,8,15,11,12,10,16,5,0],[1,17]]
set_option maxRecDepth 16384 in
def ZgC : List (List Nat) := [[w59,w2,w15,w144]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrX : Zr true Zam 3 ZgC := Zj (nl := 0) (nx := []) (Zb Zij 0 []) ZcJ (Zs true Zam 2) rfl rfl (by decide +kernel)
def ZrY := Zf ZgC
set_option maxRecDepth 16384 in
lemma ZrZ : 1 = ZgC.length := rfl
set_option maxRecDepth 16384 in
def ZgD : List (List Nat) := [[w59,w2,w3,w15,w1],[w59,w2,w1,w144,w4],[w91,w0,w2,w3,w15],[w0,w2,w3,w15,w144],[w0,w2,w3,w1,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsa : Zr true Zam 4 ZgD := Zj (nl := 1) (nx := ZrY) (Zb Zij 2 [227]) ZcJ ZrX ZrZ rfl (by decide +kernel)
def Zsb := Zf ZgD
set_option maxRecDepth 16384 in
lemma Zsc : 5 = ZgD.length := rfl
set_option maxRecDepth 16384 in
def ZgE : List (List Nat) := [[w59,w2,w3,w1,w4],[w91,w0,w2,w3,w1,w4],[w0,w2,w3,w15,w1],[w0,w2,w3,w1,w144,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsd : Zr true Zam 5 ZgE := Zj (nl := 5) (nx := Zsb) (Zb Zij 34 [0xb3873b43b0e400e6,0x1b0b1b0b30ea9145,0x2b1474b4b92b1b0b,619]) ZcJ Zsa Zsc rfl (by decide +kernel)
def Zse := Zf ZgE
set_option maxRecDepth 16384 in
lemma Zsf : 4 = ZgE.length := rfl
set_option maxRecDepth 16384 in
def ZgF : List (List Nat) := [[w0,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsg : Zr true Zam 6 ZgF := Zj (nl := 4) (nx := Zse) (Zb Zij 22 [0x1551e11e56e037e0,0x1e292e2782b83e]) ZcJ Zsd Zsf rfl (by decide +kernel)
def Zyt := Zf ZgF
set_option maxRecDepth 16384 in
lemma Zyu : 1 = ZgF.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxc : ZP true ZaJ Zam 7 := Zt Zbf Zsg (by decide +kernel)

def ZbH : Nat := 255297434568818602
def ZcK : List Nat := [0,1,2,3,4]
def ZpX : List (Nat × Nat × Nat) := [(0,0,1),(1,21,23),(2,17,21),(3,0,8),(4,5,21)]
set_option maxHeartbeats 0 in
lemma Zik : Zw ZbH ZcK ZpX = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zsh : Zc true ZcK ZbH (4294901760,5,[0,1,2,3],false) := Zn (w := 16) Zik ZcH ZpI (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZkI : List ZD := [(4294901760,5,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoS : ∀ p ∈ ZkI, Zc true ZcK ZbH p := by
  intro p hp
  simp only [ZkI, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zsh
set_option maxRecDepth 16384 in
def Zxd : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zil : ZI := (Zxd.map (ZL true ZkI),[],[[]],[1,3,5,7,8,9,10,11,12,13,14,15,17,19,23,24,25],[0,2,4,6,16,18,20,21,22,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvy : ZG true ZcK ZbH Zil := ZC (Zu ZoS (by decide +kernel)) (by decide +kernel)
def Zvz : List Nat := [2,8,32,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,8388608,16777216,33554432]
def ZvA : List Nat := [1,4,16,64,65536,262144,1048576,2097152,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def Zsi := Zf Zil.cuts
def Zsj := Zf (Zil.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsk : ZH true ZcK ZbH ZpX Zil 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) Zvz ZvA Zsi Zsj := Zx Zik Zvy (by decide +kernel)
set_option maxRecDepth 16384 in
def Zxe : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgG : List (List Nat) := [[w0,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsl : Zr true ZbH 5 ZgG := Zj (nl := 0) (nx := []) (Zb Zxe 2 [1504]) Zsk (Zs true ZbH 4) rfl rfl (by decide +kernel)
def Zyv := Zf ZgG
set_option maxRecDepth 16384 in
lemma Zyw : 1 = ZgG.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxf : ZP true ZcK ZbH 6 := Zt Zik Zsl (by decide +kernel)

def ZbI : Nat := 3241743991816649980
def ZcL : List Nat := [0,1,2,3,4]
def ZpY : List (Nat × Nat × Nat) := [(0,28,29),(1,0,2),(2,0,4),(3,20,28),(4,12,28)]
set_option maxHeartbeats 0 in
lemma Zim : Zw ZbI ZcL ZpY = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zsm : Zc true ZcL ZbI (4294901760,5,[0,1,2,3],false) := Zn (w := 16) Zim Zdi Zkp (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZkJ : List ZD := [(4294901760,5,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoT : ∀ p ∈ ZkJ, Zc true ZcL ZbI p := by
  intro p hp
  simp only [ZkJ, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zsm
set_option maxRecDepth 16384 in
def Zxg : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zin : ZI := (Zxg.map (ZL true ZkJ),[],[[]],[2,3,4,5,6,7,10,11,12,13,14,15,18,19,20,21,22,23,26,27,29],[0,1,8,9,16,17,24,25,28,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvB : ZG true ZcL ZbI Zin := ZC (Zu ZoT (by decide +kernel)) (by decide +kernel)
def ZvC : List Nat := [4,8,16,32,64,128,1024,2048,4096,8192,16384,32768,262144,524288,1048576,2097152,4194304,8388608,67108864,134217728,536870912]
def ZvD : List Nat := [1,2,256,512,65536,131072,16777216,33554432,268435456,1073741824,2147483648]
def Zsn := Zf Zin.cuts
def Zso := Zf (Zin.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsp : ZH true ZcL ZbI ZpY Zin 1 1 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) ZvC ZvD Zsn Zso := Zx Zim ZvB (by decide +kernel)
set_option maxRecDepth 16384 in
def Zxh : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgH : List (List Nat) := [[w0,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsq : Zr true ZbI 5 ZgH := Zj (nl := 0) (nx := []) (Zb Zxh 2 [3808]) Zsp (Zs true ZbI 4) rfl rfl (by decide +kernel)
def Zyx := Zf ZgH
set_option maxRecDepth 16384 in
lemma Zyy : 1 = ZgH.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxi : ZP true ZcL ZbI 6 := Zt Zim Zsq (by decide +kernel)

def ZbJ : Nat := 7993448358971600622
def ZcM : List Nat := [0,1,2,3]
def ZpZ : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,7,15)]
set_option maxHeartbeats 0 in
lemma Zio : Zw ZbJ ZcM ZpZ = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zsr : Zc true ZcM ZbJ (65280,4,[0,1,2],false) := Zn (w := 8) Zio Zdl Zky (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZkK : List ZD := [(65280,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoU : ∀ p ∈ ZkK, Zc true ZcM ZbJ p := by
  intro p hp
  simp only [ZkK, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zsr
set_option maxRecDepth 16384 in
def Zxj : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zip : ZI := (Zxj.map (ZL true ZkK),[],[[]],[1,2,3,5,6,7,9,10,11,13,14],[0,4,8,12,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvE : ZG true ZcM ZbJ Zip := ZC (Zu ZoU (by decide +kernel)) (by decide +kernel)
def ZvF : List Nat := [2,4,8,32,64,128,512,1024,2048,8192,16384]
def ZvG : List Nat := [1,16,256,4096,32768]
def Zss := Zf Zip.cuts
def Zst := Zf (Zip.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsu : ZH true ZcM ZbJ ZpZ Zip 1 1 31 11 5 32 1162219258676257 36028797018963967 ZvF ZvG Zss Zst := Zx Zio ZvE (by decide +kernel)
set_option maxRecDepth 16384 in
def Zxk : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgI : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsv : Zr true ZbJ 4 ZgI := Zj (nl := 0) (nx := []) (Zb Zxk 2 [2784]) Zsu (Zs true ZbJ 3) rfl rfl (by decide +kernel)
def Zyz := Zf ZgI
set_option maxRecDepth 16384 in
lemma ZyA : 1 = ZgI.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxl : ZP true ZcM ZbJ 5 := Zt Zio Zsv (by decide +kernel)

def ZbK : Nat := 3381691970726276846
def ZcN : List Nat := [0,1,2,3]
def Zqa : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
lemma Ziq : Zw ZbK ZcN Zqa = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zsw : Zc true ZcN ZbK (65280,3,[0,1,2],false) := Zn (w := 8) Ziq Zak Zan (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZkL : List ZD := [(65280,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoV : ∀ p ∈ ZkL, Zc true ZcN ZbK p := by
  intro p hp
  simp only [ZkL, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zsw
set_option maxRecDepth 16384 in
def Zxm : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zir : ZI := (Zxm.map (ZL true ZkL),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvH : ZG true ZcN ZbK Zir := ZC (Zu ZoV (by decide +kernel)) (by decide +kernel)
def ZvI : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def ZvJ : List Nat := [1,16,256,4096,16384,32768]
def Zsx := Zf Zir.cuts
def Zsy := Zf (Zir.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsz : ZH true ZcN ZbK Zqa Zir 1 1 63 10 6 64 18300341342965825 1152921504606846975 ZvI ZvJ Zsx Zsy := Zx Ziq ZvH (by decide +kernel)
set_option maxRecDepth 16384 in
def Zxn : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgJ : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsA : Zr true ZbK 3 ZgJ := Zj (nl := 0) (nx := []) (Zb Zxn 1 [0]) Zsz (Zs true ZbK 2) rfl rfl (by decide +kernel)
def ZyB := Zf ZgJ
set_option maxRecDepth 16384 in
lemma ZyC : 1 = ZgJ.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxo : ZP true ZcN ZbK 4 := Zt Ziq ZsA (by decide +kernel)

def Zci : Nat := 9262356915991249034
def ZdL : List Nat := [0,1,2,3]
def Zqb : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
lemma ZkM : Zw Zci ZdL Zqb = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zqc : List ZD := []
lemma ZoW : ∀ p ∈ Zqc, Zc true ZdL Zci p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def Zxp : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zis : ZI := (Zxp.map (ZL true Zqc),[],[[]],[1,3,7,15],[0,2,4,5,6,8,9,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvK : ZG true ZdL Zci Zis := ZC (Zu ZoW (by decide +kernel)) (by decide +kernel)
def ZvL : List Nat := [2,8,128,32768]
def ZvM : List Nat := [1,4,16,32,64,256,512,1024,2048,4096,8192,16384]
def ZsB := Zf Zis.cuts
def ZsC := Zf (Zis.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsD : ZH true ZdL Zci Zqb Zis 0 0 4095 4 12 4096 68736258049 281474976710655 ZvL ZvM ZsB ZsC := Zx ZkM ZvK (by decide +kernel)
set_option maxRecDepth 16384 in
def Zxq : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgK : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsE : Zr true Zci 3 ZgK := Zj (nl := 0) (nx := []) (Zb Zxq 0 []) ZsD (Zs true Zci 2) rfl rfl (by decide +kernel)
def ZyD := Zf ZgK
set_option maxRecDepth 16384 in
lemma ZyE : 1 = ZgK.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxr : ZP true ZdL Zci 4 := Zt ZkM ZsE (by decide +kernel)

def ZbL : Nat := 3092331279373970154
def ZcO : List Nat := [0,1,2,3]
def Zqd : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
set_option maxHeartbeats 0 in
lemma Zit : Zw ZbL ZcO Zqd = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZsF : Zc true ZcO ZbL (61680,3,[0,1,3],false) := Zn (w := 4) Zit Zak Zan (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZkN : List ZD := [(61680,3,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoX : ∀ p ∈ ZkN, Zc true ZcO ZbL p := by
  intro p hp
  simp only [ZkN, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZsF
set_option maxRecDepth 16384 in
def Zxs : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Ziu : ZI := (Zxs.map (ZL true ZkN),[],[[]],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvN : ZG true ZcO ZbL Ziu := ZC (Zu ZoX (by decide +kernel)) (by decide +kernel)
def ZvO : List Nat := [2,8,32,64,128,512,2048,8192]
def ZvP : List Nat := [1,4,16,256,1024,4096,16384,32768]
def ZsG := Zf Ziu.cuts
def ZsH := Zf (Ziu.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsI : ZH true ZcO ZbL Zqd Ziu 1 1 255 8 8 256 72340172838076673 18446744073709551615 ZvO ZvP ZsG ZsH := Zx Zit ZvN (by decide +kernel)
set_option maxRecDepth 16384 in
def Zxt : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgL : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsJ : Zr true ZbL 3 ZgL := Zj (nl := 0) (nx := []) (Zb Zxt 1 [0]) ZsI (Zs true ZbL 2) rfl rfl (by decide +kernel)
def ZyF := Zf ZgL
set_option maxRecDepth 16384 in
lemma ZyG : 1 = ZgL.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxu : ZP true ZcO ZbL 4 := Zt Zit ZsJ (by decide +kernel)

def Zcj : Nat := 646839366466537722
def ZdM : List Nat := [0,1,2,3]
def Zqe : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
lemma Ziv : Zw Zcj ZdM Zqe = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zqf : List ZD := []
lemma ZoY : ∀ p ∈ Zqf, Zc true ZdM Zcj p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def Zxv : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Ziw : ZI := (Zxv.map (ZL true Zqf),[],[[]],[1,3,4,5,6,7,11],[0,2,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvQ : ZG true ZdM Zcj Ziw := ZC (Zu ZoY (by decide +kernel)) (by decide +kernel)
def ZvR : List Nat := [2,8,16,32,64,128,2048]
def ZvS : List Nat := [1,4,256,512,1024,4096,8192,16384,32768]
def ZsK := Zf Ziw.cuts
def ZsL := Zf (Ziw.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsM : ZH true ZdM Zcj Zqe Ziw 0 0 511 7 9 512 18049651735527937 9223372036854775807 ZvR ZvS ZsK ZsL := Zx Ziv ZvQ (by decide +kernel)
set_option maxRecDepth 16384 in
def Zxw : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgM : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsN : Zr true Zcj 3 ZgM := Zj (nl := 0) (nx := []) (Zb Zxw 0 []) ZsM (Zs true Zcj 2) rfl rfl (by decide +kernel)
def ZyH := Zf ZgM
set_option maxRecDepth 16384 in
lemma ZyI : 1 = ZgM.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqg : ZP true ZdM Zcj 4 := Zt Ziv ZsN (by decide +kernel)

def Zao : Nat := 3092565492530610158
def ZaK : List Nat := [0,1,2,3,4]
def Zqh : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,18,22),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
lemma Zbg : Zw Zao ZaK Zqh = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZsO : Zc true ZaK Zao (3435973836,4,[4,3,2,0],true) := Zn (w := 2) Zbg ZkM Zxr (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZsP : Zc true ZaK Zao (4294901760,4,[0,1,2,3],false) := Zn (w := 16) Zbg Zit Zxu (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZsQ : Zc true ZaK Zao (1431655765,4,[1,2,3,4],false) := Zn (w := 0) Zbg Ziv Zqg (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZsR : Zc true ZaK Zao (4042260480,3,[0,1,3],false) := Zn (w := 20) Zbg Zak Zan (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZsS : Zc true ZaK Zao (1347440720,3,[1,3,4],false) := Zn (w := 4) Zbg Zak Zan (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZsT : Zc true ZaK Zao (4042322160,5,[0,1,3,4],false) := Zn (w := 4) Zbg Zch ZkG (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZsU : Zc true ZaK Zao (3435921408,3,[0,2,3],false) := Zn (w := 18) Zbg Zak Zan (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZkO : List ZD := [(3435973836,4,[4,3,2,0],true),(4294901760,4,[0,1,2,3],false),(1431655765,4,[1,2,3,4],false),(4042260480,3,[0,1,3],false),(1347440720,3,[1,3,4],false),(4042322160,5,[0,1,3,4],false),(3435921408,3,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZoZ : ∀ p ∈ ZkO, Zc true ZaK Zao p := by
  intro p hp
  simp only [ZkO, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ZsO
  · exact ZsP
  · exact ZsQ
  · exact ZsR
  · exact ZsS
  · exact ZsT
  · exact ZsU
set_option maxRecDepth 16384 in
def Zxx : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(5,[(0,2,3)])]
set_option maxRecDepth 16384 in
def Zix : ZI := (Zxx.map (ZL true ZkO),[],[[]],[1,2,3,5,6,7,8,9,10,11,12,13,14,15,17,19,21,22,23,25,27,29],[0,4,16,18,20,24,26,28,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvT : ZG true ZaK Zao Zix := ZC (Zu ZoZ (by decide +kernel)) (by decide +kernel)
def ZvU : List Nat := [2,4,8,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,134217728,536870912]
def ZvV : List Nat := [1,16,65536,262144,1048576,16777216,67108864,268435456,1073741824,2147483648]
def ZsV := Zf Zix.cuts
def ZsW := Zf (Zix.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZgN : ZH true ZaK Zao Zqh Zix 8 8 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) ZvU ZvV ZsV ZsW := Zx Zbg ZvT (by decide +kernel)
set_option maxRecDepth 16384 in
def ZkP : List (List Nat) := [[5,6,3,0,1,4,8,9,10,2,12,13,14,11,7,17],[15,16]]
set_option maxRecDepth 16384 in
def ZgO : List (List Nat) := [[w55,w0,w132,w1,w4],[w54,w0,w132,w1,w4],[w131,w0,w2,w29,w1],[0x2a2a2a2a2a2a2a2a,w132,w2,w1,w4],[w187,w0,w3,w1,w4],[w230,w0,w2,w1,w4],[w132,w2,0xeaeaeaeaeaeaeaea,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsX : Zr true Zao 4 ZgO := Zj (nl := 0) (nx := []) (Zb ZkP 0 []) ZgN (Zs true Zao 3) rfl rfl (by decide +kernel)
def ZsY := Zf ZgO
set_option maxRecDepth 16384 in
lemma ZsZ : 7 = ZgO.length := rfl
set_option maxRecDepth 16384 in
def ZgP : List (List Nat) := [[w55,w0,w2,w3,w1,w4],[w129,w0,w2,w3,w1,w4],[w54,w0,w2,w3,w1,w4],[w168,w0,w2,w3,w1,w4],[w131,w0,w2,w3,w1,w4],[w0,w132,w2,w1,w4],[w0,w74,w2,w3,w1,w4],[w0,w2,w29,w1,w4],[w0,w2,w3,w15,w1,w4],[w0,w2,w3,w1,w26,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zta : Zr true Zao 5 ZgP := Zj (nl := 7) (nx := ZsY) (Zb ZkP 25 [0x22732b1b80b2a376,0x3b2211842260e1]) ZgN ZsX ZsZ rfl (by decide +kernel)
def Ztb := Zf ZgP
set_option maxRecDepth 16384 in
lemma Ztc : 10 = ZgP.length := rfl
set_option maxRecDepth 16384 in
def ZgQ : List (List Nat) := [[w0,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztd : Zr true Zao 6 ZgQ := Zj (nl := 10) (nx := Ztb) (Zb ZkP 31 [0xa4492b94b2e58339,0x2e02e1631b1e00b0,0x7446b1e05b]) ZgN Zta Ztc rfl (by decide +kernel)
def ZyJ := Zf ZgQ
set_option maxRecDepth 16384 in
lemma ZyK : 1 = ZgQ.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxy : ZP true ZaK Zao 7 := Zt Zbg Ztd (by decide +kernel)

def Zck : Nat := 9845019008500271264
def ZdN : List Nat := [0,1,2,3]
def Zqi : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
lemma ZkQ : Zw Zck ZdN Zqi = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zqj : List ZD := []
lemma Zpa : ∀ p ∈ Zqj, Zc true ZdN Zck p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def Zxz : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Ziy : ZI := (Zxz.map (ZL true Zqj),[],[[]],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvW : ZG true ZdN Zck Ziy := ZC (Zu Zpa (by decide +kernel)) (by decide +kernel)
def ZvX : List Nat := [32,128,2048,32768]
def ZvY : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384]
def Zte := Zf Ziy.cuts
def Ztf := Zf (Ziy.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztg : ZH true ZdN Zck Zqi Ziy 0 0 4095 4 12 4096 68736258049 281474976710655 ZvX ZvY Zte Ztf := Zx ZkQ ZvW (by decide +kernel)
set_option maxRecDepth 16384 in
def ZxA : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgR : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zth : Zr true Zck 3 ZgR := Zj (nl := 0) (nx := []) (Zb ZxA 0 []) Ztg (Zs true Zck 2) rfl rfl (by decide +kernel)
def ZyL := Zf ZgR
set_option maxRecDepth 16384 in
lemma ZyM : 1 = ZgR.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxB : ZP true ZdN Zck 4 := Zt ZkQ Zth (by decide +kernel)

def Zcl : Nat := 9259588337121929864
def ZdO : List Nat := [0,1,2,3,4]
def Zqk : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,19,23),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
lemma ZkR : Zw Zcl ZdO Zqk = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zql : List ZD := []
lemma Zpb : ∀ p ∈ Zql, Zc true ZdO Zcl p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZxC : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Ziz : ZI := (ZxC.map (ZL true Zql),[],[[]],[3,7,9,11,13,15,23,31],[0,1,2,4,5,6,8,10,12,14,16,17,18,19,20,21,22,24,25,26,27,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvZ : ZG true ZdO Zcl Ziz := ZC (Zu Zpb (by decide +kernel)) (by decide +kernel)
def Zwa : List Nat := [8,128,512,2048,8192,32768,8388608,2147483648]
def Zwb : List Nat := [1,2,4,16,32,64,256,1024,4096,16384,65536,131072,262144,524288,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824]
def Zti := Zf Ziz.cuts
def Ztj := Zf (Ziz.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztk : ZH true ZdO Zcl Zqk Ziz 0 0 16777215 8 24 16777216 (ofL [281474993487873,68719480832,281474993487873]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,4095]) Zwa Zwb Zti Ztj := Zx ZkR ZvZ (by decide +kernel)
set_option maxRecDepth 16384 in
def ZxD : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgS : List (List Nat) := [[w0,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztl : Zr true Zcl 4 ZgS := Zj (nl := 0) (nx := []) (Zb ZxD 0 []) Ztk (Zs true Zcl 3) rfl rfl (by decide +kernel)
def ZyN := Zf ZgS
set_option maxRecDepth 16384 in
lemma ZyO : 1 = ZgS.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxE : ZP true ZdO Zcl 5 := Zt ZkR Ztl (by decide +kernel)

def ZbM : Nat := 16918593244853103338
def ZcP : List Nat := [0,1,2,3,4]
def Zqm : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,21,29),(4,5,21)]
set_option maxHeartbeats 0 in
lemma ZiA : Zw ZbM ZcP Zqm = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Ztm : Zc true ZcP ZbM (4294901760,4,[0,1,2,3],false) := Zn (w := 16) ZiA Zkt ZuD (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZkS : List ZD := [(4294901760,4,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zpc : ∀ p ∈ ZkS, Zc true ZcP ZbM p := by
  intro p hp
  simp only [ZkS, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Ztm
set_option maxRecDepth 16384 in
def ZxF : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZiB : ZI := (ZxF.map (ZL true ZkS),[],[[]],[1,3,5,6,7,9,11,13,14,15,17,19,22,23,25,27,29,30,31],[0,2,4,8,10,12,16,18,20,21,24,26,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwc : ZG true ZcP ZbM ZiB := ZC (Zu Zpc (by decide +kernel)) (by decide +kernel)
def Zwd : List Nat := [2,8,32,64,128,512,2048,8192,16384,32768,131072,524288,4194304,8388608,33554432,134217728,536870912,1073741824,2147483648]
def Zwe : List Nat := [1,4,16,256,1024,4096,65536,262144,1048576,2097152,16777216,67108864,268435456]
def Ztn := Zf ZiB.cuts
def Zto := Zf (ZiB.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztp : ZH true ZcP ZbM Zqm ZiB 1 1 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) Zwd Zwe Ztn Zto := Zx ZiA Zwc (by decide +kernel)
set_option maxRecDepth 16384 in
def ZxG : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgT : List (List Nat) := [[w0,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztq : Zr true ZbM 4 ZgT := Zj (nl := 0) (nx := []) (Zb ZxG 1 [0]) Ztp (Zs true ZbM 3) rfl rfl (by decide +kernel)
def ZyP := Zf ZgT
set_option maxRecDepth 16384 in
lemma ZyQ : 1 = ZgT.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxH : ZP true ZcP ZbM 5 := Zt ZiA Ztq (by decide +kernel)

def Zg : Nat := 15046614316263625011
set_option maxHeartbeats 0 in
lemma Ztr : Zg < 2 ^ 64 := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zts : ZaU Zg stop_T = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Ztt : Zc true stop_R stop_T (17361641481138401520,9,[0,3,1,4,5],false) := Zn (w := 4) stop_B Zad ZpN (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztu : Zc true stop_R stop_T (3689348814741910323,6,[0,5,3,4,2],false) := Zn (w := 0) stop_B ZcI ZwZ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztv : Zc true stop_R stop_T (18446462603027742720,7,[0,3,1,5,2],false) := Zn (w := 16) stop_B Zbf Zxc (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztw : Zc true stop_R stop_T (6148914691236517205,6,[1,4,3,5,2],false) := Zn (w := 0) stop_B Zik Zxf (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztx : Zc true stop_R stop_T (71777214294589695,6,[0,1,5,2,4],false) := Zn (w := 0) stop_B Zim Zxi (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zty : Zc true stop_R stop_T (71776119077928960,5,[0,1,5,2],false) := Zn (w := 16) stop_B Zdi Zkp (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztz : Zc true stop_R stop_T (18374686483949813760,5,[0,1,5,2],false) := Zn (w := 24) stop_B Zch ZkG (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtA : Zc true stop_R stop_T (47851476196393130,5,[1,5,2,4],false) := Zn (w := 1) stop_B Zio Zxl (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtB : Zc true stop_R stop_T (23925738098196565,4,[1,5,2,4],false) := Zn (w := 0) stop_B Ziq Zxo (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtC : Zc true stop_R stop_T (18374966859414961920,7,[0,1,4,5,2],false) := Zn (w := 8) stop_B Zbg Zxy (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zpd : Zc true stop_R stop_T (56294136361779,4,[0,5,3,2],false) := Zn (w := 0) stop_B ZdK ZkD (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zpe : Zc true stop_R stop_T (4919131752989213764,4,[2,5,3,4],true) := Zn (w := 2) stop_B ZkQ ZxB (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zpf : Zc true stop_R stop_T (3689292520605548544,4,[0,5,3,2],false) := Zn (w := 16) stop_B ZdI ZkC (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zpg : Zc true stop_R stop_T (13835269164735971328,3,[0,4,5],false) := Zn (w := 14) stop_B Zak Zan (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zph : Zc true stop_R stop_T (6124988953138320640,4,[1,4,5,2],false) := Zn (w := 8) stop_B Ziv Zqg (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zpi : Zc true stop_R stop_T (18446744069414584320,5,[2,4,1,3,0],true) := Zn (w := 32) stop_B ZkR ZxE (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zpj : Zc true stop_R stop_T (12297641735351828480,5,[3,1,5,2],false) := Zn (w := 17) stop_B Zgj Zoz (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zpk : Zc true stop_R stop_T (4629771061636907072,3,[5,3,4],true) := Zn (w := 6) stop_B Zdn Zjo (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zpl : Zc true stop_R stop_T (6124895494649937920,3,[1,5,2],false) := Zn (w := 24) stop_B Zak Zan (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zpm : Zc true stop_R stop_T (11574251045037015040,4,[3,1,5],false) := Zn (w := 21) stop_B Zgh Zox (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zpn : Zc true stop_R stop_T (47850746051952640,4,[1,5,2],false) := Zn (w := 17) stop_B Zdl Zky (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zpo : Zc true stop_R stop_T (4294967295,5,[1,0,3,4,2],false) := Zn (w := 0) stop_B ZiA ZxH (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zpp : Zc true stop_R stop_T (65535,4,[0,1,3,2],false) := Zn (w := 0) stop_B ZdK ZkD (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zpq : Zc true stop_R stop_T (67553994426286080,4,[0,1,5],false) := Zn (w := 20) stop_B Zdh Zkn (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zpr : Zc true stop_R stop_T (17361641477096079360,4,[4,1,3,0],true) := Zn (w := 36) stop_B Zkv ZuK (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zps : Zc true stop_R stop_T (45036683478958240,4,[1,5,4],false) := Zn (w := 5) stop_B Zdl Zky (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zpt : Zc true stop_R stop_T (17293822573129236480,3,[0,1,5],false) := Zn (w := 28) stop_B Zak Zan (by decide +kernel)
set_option maxRecDepth 16384 in
def ZkT : List ZD := [(17361641481138401520,9,[0,3,1,4,5],false),(3689348814741910323,6,[0,5,3,4,2],false),(18446462603027742720,7,[0,3,1,5,2],false),(6148914691236517205,6,[1,4,3,5,2],false),(71777214294589695,6,[0,1,5,2,4],false),(71776119077928960,5,[0,1,5,2],false),(18374686483949813760,5,[0,1,5,2],false),(47851476196393130,5,[1,5,2,4],false),(23925738098196565,4,[1,5,2,4],false),(18374966859414961920,7,[0,1,4,5,2],false),(56294136361779,4,[0,5,3,2],false),(4919131752989213764,4,[2,5,3,4],true),(3689292520605548544,4,[0,5,3,2],false),(13835269164735971328,3,[0,4,5],false),(6124988953138320640,4,[1,4,5,2],false),(18446744069414584320,5,[2,4,1,3,0],true),(12297641735351828480,5,[3,1,5,2],false),(4629771061636907072,3,[5,3,4],true),(6124895494649937920,3,[1,5,2],false),(11574251045037015040,4,[3,1,5],false),(47850746051952640,4,[1,5,2],false),(4294967295,5,[1,0,3,4,2],false),(65535,4,[0,1,3,2],false),(67553994426286080,4,[0,1,5],false),(17361641477096079360,4,[4,1,3,0],true),(45036683478958240,4,[1,5,4],false),(17293822573129236480,3,[0,1,5],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zpu : ∀ p ∈ ZkT, Zc true stop_R stop_T p := by
  intro p hp
  simp only [ZkT, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Ztt
  · exact Ztu
  · exact Ztv
  · exact Ztw
  · exact Ztx
  · exact Zty
  · exact Ztz
  · exact ZtA
  · exact ZtB
  · exact ZtC
  · exact Zpd
  · exact Zpe
  · exact Zpf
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
set_option maxRecDepth 16384 in
def ZxI : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(1,[]),(2,[]),(3,[]),(0,[(0,0,1),(0,2,5),(1,4,6)]),(4,[]),(5,[]),(0,[(0,0,1),(0,2,5)]),(0,[(0,0,1),(0,0,2),(1,1,6)]),(6,[]),(7,[]),(8,[]),(0,[(0,0,2),(1,1,5)]),(9,[(0,0,1)]),(0,[(0,0,2),(1,1,5),(1,4,5)]),(10,[]),(0,[(0,0,2),(1,1,5),(1,2,4)]),(11,[]),(12,[]),(9,[]),(0,[(1,0,2),(0,0,2),(1,1,6)]),(0,[(1,0,4),(0,0,2),(1,1,6)]),(13,[]),(0,[(0,0,2),(0,3,5),(1,4,6)]),(0,[(1,2,4),(0,0,2),(0,3,6)]),(0,[(0,0,2),(0,3,5)]),(14,[]),(0,[(0,0,1),(0,0,2),(1,3,6)]),(0,[(1,2,4),(0,0,2),(0,4,6)]),(0,[(0,0,2),(0,4,5)]),(0,[(1,2,4),(0,0,2)]),(0,[(0,0,2),(1,4,5)]),(15,[]),(2,[(1,0,2)]),(0,[(1,0,2),(0,0,2)]),(16,[]),(0,[(0,0,2),(1,0,1)]),(0,[(1,0,3)]),(0,[(0,0,2),(1,0,3)]),(0,[(0,0,2),(1,0,4)]),(0,[(0,0,2),(1,1,2)]),(2,[(1,2,3)]),(2,[(1,2,3),(0,4,5)]),(17,[]),(0,[(0,1,3)]),(18,[]),(0,[(0,0,2),(1,1,3)]),(19,[]),(0,[(0,1,4)]),(0,[(0,0,2),(0,1,4),(1,5,6)]),(0,[(0,0,2),(0,1,4)]),(0,[(0,0,2),(1,1,4)]),(0,[(1,0,2)]),(20,[]),(0,[(1,0,2),(0,0,1)]),(0,[(0,0,1),(1,0,2),(0,4,6)]),(0,[(1,2,4),(0,2,3),(1,0,6)]),(0,[(0,2,3),(1,0,5)]),(0,[(0,3,4),(0,2,3),(1,0,6)]),(21,[]),(0,[(0,2,4),(0,0,1),(1,2,6)]),(0,[(0,0,1),(1,2,5)]),(22,[]),(0,[(0,2,4),(1,0,2)]),(9,[(0,1,3)]),(0,[(0,0,4),(1,2,5)]),(0,[(1,0,2),(0,1,5)]),(0,[(1,0,2),(0,4,5)]),(6,[(1,0,1)]),(20,[(0,1,2)]),(0,[]),(0,[(0,0,1),(0,2,4),(1,5,6)]),(0,[(0,2,3),(0,0,1),(1,2,6)]),(0,[(0,0,1)]),(0,[(0,0,1),(0,3,5)]),(0,[(0,0,1),(0,4,5)]),(0,[(0,0,1),(1,4,5)]),(0,[(1,0,1),(0,0,1),(1,4,6)]),(0,[(0,0,4),(0,0,1),(1,4,6)]),(0,[(0,0,1),(1,4,5),(0,0,6)]),(9,[(1,0,3)]),(0,[(0,2,4),(0,0,1),(1,4,6)]),(0,[(1,1,3),(0,0,1),(1,4,6)]),(23,[]),(0,[(0,0,1),(0,0,4)]),(9,[(0,1,2)]),(0,[(0,0,1),(0,2,4)]),(0,[(1,0,1)]),(0,[(1,0,1),(0,2,5)]),(0,[(0,2,4),(1,0,1)]),(0,[(1,0,1),(0,4,5)]),(0,[(0,0,3)]),(0,[(0,0,3),(0,4,5)]),(0,[(0,0,3),(1,1,4)]),(0,[(0,2,3),(1,0,3)]),(0,[(1,0,3),(0,2,3),(1,1,6)]),(0,[(1,0,3),(0,2,3),(0,4,6)]),(2,[(3,2,3)]),(0,[(0,2,3),(1,0,3),(1,2,4)]),(0,[(1,2,4),(0,2,3),(1,0,3),(0,4,7)]),(0,[(1,0,3),(0,2,5),(1,4,6)]),(0,[(0,0,1),(1,2,4),(0,3,6)]),(0,[(1,2,4),(1,0,3),(0,2,6)]),(0,[(1,2,4),(0,3,4),(1,0,3),(0,2,7)]),(0,[(1,0,3),(0,2,5)]),(0,[(0,2,4),(1,0,3)]),(0,[(1,0,3),(1,2,4)]),(1,[(0,1,4)]),(0,[(0,3,4),(1,0,3),(1,2,4)]),(0,[(1,0,3),(1,2,4),(0,3,6)]),(0,[(1,2,4),(1,0,3),(0,4,6)]),(0,[(1,0,3),(1,2,4),(0,5,6)]),(0,[(0,3,4),(1,0,3)]),(0,[(0,3,4),(1,0,3),(1,1,5)]),(0,[(1,0,3),(0,4,5)]),(0,[(0,0,4)]),(0,[(0,0,4),(1,1,5)]),(0,[(1,0,4),(0,0,4),(1,1,6)]),(0,[(0,0,4),(1,0,4)]),(0,[(0,0,4),(1,0,4),(0,1,6)]),(0,[(0,0,4),(0,1,2)]),(0,[(0,0,4),(1,1,4)]),(0,[(1,0,4)]),(0,[(1,1,2),(1,0,4)]),(0,[(1,0,4),(1,1,2),(0,5,6)]),(0,[(1,0,4),(0,2,3),(1,1,6)]),(0,[(0,2,4),(1,0,4)]),(0,[(0,2,4),(1,0,4),(1,2,4)]),(0,[(1,0,4),(1,2,4)]),(0,[(1,0,4),(1,2,4),(0,0,6)]),(0,[(1,2,4),(1,0,4),(0,2,6)]),(24,[]),(0,[(1,0,4),(0,2,5)]),(0,[(1,0,4),(0,3,4),(1,1,6)]),(0,[(0,1,2)]),(0,[(0,1,2),(1,4,5),(0,3,6)]),(0,[(0,1,2),(1,4,5)]),(0,[(0,1,2),(1,1,2)]),(0,[(1,1,2)]),(0,[(1,1,2),(0,0,5)]),(0,[(1,1,2),(0,2,3),(1,0,6)]),(0,[(0,2,3),(1,1,2)]),(0,[(0,2,4),(1,1,2)]),(0,[(0,1,4),(1,2,5)]),(0,[(1,1,2),(0,3,5)]),(0,[(1,1,2),(0,4,5)]),(0,[(1,1,2),(0,3,4)]),(0,[(0,2,3),(1,0,5),(1,1,5)]),(0,[(1,2,4),(0,2,3),(1,0,6),(0,3,4)]),(9,[(0,1,2),(1,0,5)]),(25,[]),(0,[(0,2,3)]),(0,[(0,2,3),(1,1,5)]),(0,[(1,2,4),(0,2,3),(1,1,6),(0,3,4)]),(0,[(1,2,4),(0,2,3),(1,1,6)]),(0,[(0,2,3),(0,4,5)]),(0,[(1,2,4),(0,2,3)]),(0,[(1,2,4),(0,2,3),(0,3,4)]),(0,[(0,2,3),(1,4,5)]),(0,[(1,2,4),(0,3,5)]),(0,[(1,2,3),(0,2,3)]),(0,[(1,2,4),(0,3,4),(0,2,3),(2,5,7)]),(0,[(0,2,3),(1,2,4),(3,5,6)]),(0,[(0,2,3),(1,2,4),(3,3,6)]),(0,[(0,2,3),(1,2,4),(0,3,4),(2,6,7)]),(26,[]),(0,[(1,2,4),(0,2,3),(0,3,4),(1,1,7)]),(0,[(0,2,3),(1,2,4),(0,3,4),(2,6,7),(1,1,7)]),(0,[(0,2,3),(1,2,4),(3,5,6),(0,3,6)]),(0,[(1,2,4),(0,2,3),(0,3,5)]),(0,[(0,2,3),(1,1,3)]),(0,[(0,2,3),(1,1,4),(0,0,6)]),(0,[(0,2,3),(1,1,4)]),(0,[(0,2,3),(0,3,4)]),(0,[(0,2,3),(0,3,4),(1,1,6)]),(0,[(1,2,3)]),(0,[(0,3,4),(1,2,5)]),(0,[(1,2,3),(0,4,5)]),(0,[(0,2,4),(1,0,5)]),(0,[(0,2,4)]),(0,[(0,2,4),(1,1,5)]),(0,[(0,2,4),(1,2,4)]),(0,[(0,2,4),(1,2,4),(3,3,6)]),(0,[(0,2,4),(1,1,3),(0,0,6)]),(0,[(0,2,4),(1,1,3)]),(0,[(0,2,4),(1,1,4),(0,0,6)]),(0,[(0,2,4),(1,1,4)]),(0,[(1,2,4)]),(0,[(1,2,4),(0,0,5)]),(0,[(0,3,4),(1,2,4)]),(0,[(1,2,4),(3,3,5),(0,3,4)]),(0,[(1,2,4),(3,3,5)]),(0,[(0,1,4),(1,2,4)]),(0,[(0,3,4),(1,2,4),(0,3,6)]),(0,[(0,1,3),(1,2,4)]),(0,[(1,2,4),(0,1,3),(0,3,4)]),(0,[(0,1,4),(1,2,4),(3,5,6)]),(0,[(1,2,4),(0,3,4),(2,5,6)]),(0,[(1,2,4),(0,3,4),(1,1,6)]),(0,[(1,2,4),(0,3,4),(2,5,6),(1,1,6)]),(0,[(1,2,4),(0,3,5),(0,3,4),(2,5,7)]),(0,[(1,2,4),(0,3,5),(1,0,6)]),(0,[(1,2,4),(0,3,5),(1,1,6)]),(0,[(1,2,4),(0,3,5),(3,3,5)]),(0,[(1,2,4),(3,1,5)]),(0,[(0,1,3),(1,2,5)]),(0,[(0,1,3),(1,4,5)]),(0,[(0,1,3),(0,3,4)]),(0,[(1,1,3),(0,0,5)]),(0,[(1,1,3)]),(0,[(1,1,3),(0,2,5)]),(9,[(0,3,4)]),(0,[(1,1,3),(0,4,5)]),(0,[(0,1,4),(1,1,4)]),(0,[(1,1,4)]),(0,[(1,1,4),(0,0,5)]),(0,[(0,3,4),(1,1,4),(0,0,6)]),(0,[(1,1,4),(0,2,5)]),(0,[(0,0,1),(1,1,4),(0,3,6)]),(0,[(0,3,4),(1,1,4)]),(9,[(0,2,4)]),(9,[(0,2,4),(3,0,4)]),(0,[(1,1,4),(0,3,5)]),(0,[(0,3,4)]),(0,[(0,3,4),(1,0,5),(1,1,5)]),(0,[(0,3,4),(1,1,5),(0,0,6)]),(0,[(0,3,4),(1,1,5)]),(0,[(0,3,4),(1,3,4)]),(0,[(1,3,4)]),(0,[(1,3,4),(0,2,5)])]
set_option maxRecDepth 16384 in
def Zjp : List Zaf := ZxI.map (ZL true ZkT)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zjw : ∀ x ∈ Zjp, ZbX true stop_R stop_T x := Zu Zpu (by decide +kernel)
set_option maxRecDepth 16384 in
def Zwf : List Nat := [73,906,3381,926,3998,4093,2,3571,2982,521,32,3364,4079,2991,3376,4063,1373,327,3870,357,1562,2852,1821,902,3994248,14113808,7925888,3993988,7722894,15729614,14783041,7695732,16242574,16244224,3993729,12515456]
set_option maxRecDepth 16384 in
def Zwg : List Nat := [3494862,11979008,11265932,11265934,5824640,6118772,12511630,2363584,12511616,12511118,12549492,8355188,12511668,10452340,11978752,2654785,3990156,15460236,15460238,15722380,13598068,9403764,14108672,13329812,3990932,2680212,12503040,16246670,14149518,16213390,14116750,16173056,10143744,12512108,12510158,16240152,11979020,3989908,16239988,12576654,6652480,8382350,12511660,16219508,6623808,2392192,3989889,12509761,12509377,5050561,16216257,12650496,8351937,8243086,10176512,12648576,3989697]
set_option maxRecDepth 16384 in
def Zh : List (List Nat) := [[22,15,17,1,9,10,3,6,2,62,5,35,1048705,47,32,18],[59,41,26,53,11,0,43,1048706,4604,19,1048703,1583,1048707,4509,131,1553],[4147,1048702,1490,16,1127,83,1942,1048708,3887,1097,189,4005,157,1575,4511,2087],[159,13,1048713,4416,1849,4397,69,1048701,4381,1545,68,156,30,1934,33,107],[64,1048709,187,2103,1460,641,2010,1048710,2057,1098,1048715,4052,3548,4932,3794,3430],[1048727,1048700,1128,1048712,2576,56,85,1048717,2144,1004,1034,1048720,1048699,3940,1118,45],[1994,165,1048718,1485,1048711,1096,80,3860,60,1048714,1048719,1048721,1048697,1048698,5122,1048696],[108,4927,5029,4497,1048704,1048723,1048716,1477,20,1048690,1630,42,101,1964,1048724,148],[97,1048733,1048695,1048726,1671,1949,1323,4432,1048694,3990,4525,1005,1200,4834,1482,2483],[1048725,1048729,1048734,1048670,671,1048732,226,65,3884,5141,76,1048741,192,34,1048750,1048737],[1687,1048689,191,5154,4590,8,48,1452,1841,4396,1048743,1048746,1126,1048722,1048739,1492],[3939,1048728,1048758,44,1048730,1048691,1048738,1048766,1048731,640,136,2607,31,161,1048736,1048692],[1048764,670,181,4,57,3873,1048693,1048688,1048664,1048675,162,1048751,1048765,1048784,147,4467],[1048786,128,1293,4924,81,58,21,37,1048752,1048682,1048742,1048748,1048761,1048735,1048747,1048762],[1048769,1048768,1048686,4475,4685,4687,1048807,4470,194,1965,106,214,63,71,14,113],[1856,12,1980,61,116,152,4839,112,383,1048661,382,149,1048665,4083,1048648,2119],[1496,1048659,1600,1048796,1088,1048654,4020,3892,2128,4598,127]]
lemma capStep {D D' : List Zi} (hD : Zd Zg D) (hs : List Nat) (h : Zdo Zg Zjp D Zwg Zwf D' hs = true) : Zd Zg D' := ZiY Ztr Zts Zjw hD D' hs h
set_option maxRecDepth 16384 in
def Ze : List (List Nat) := [[w0,w1,w5,w2,w3,w4,w6,w7,w8,w9,w10,w11,w12,w13,w14,w16],[w17,w18,w20,w19,w23,w22,w27,w30,w32,w34,w33,w35,w36,w37,w39,w38],[w40,w41,w31,w43,w15,w44,w42,w46,w45,w47,w26,w51,w50,w49,w53,w57],[w56,w58,w61,w60,w62,w64,w52,w66,w67,w68,w69,w70,w71,w75,w82,w80],[w81,w79,w85,w84,w89,w88,w87,w96,w97,w98,w94,w95,w100,w99,w93,w92],[w74,w104,w28,w103,w111,w109,w110,w108,w107,w119,w117,w115,w116,w118,w114,w124],[w123,w122,w139,w136,w137,w138,w135,w134,w156,w158,w153,w152,w155,w150,w157,w146],[w133,w149,w147,w148,w154,w113,w151,w174,w176,w178,w171,w177,w172,w175,w169,w130],[w145,w170,w173,w24,w29,w205,w211,w206,w209,w197,w198,w207,w208,w201,w210,w203],[w204,w192,w194,w202,w199,w193,w195,w200,w196,w254,w255,w251,w252,w253,w245,w244],[w243,w246,w249,w247,w236,w248,w250,w233,w239,w235,w234,w232,w241,w242,w237,w238],[w240,w166,w338,w337,w346,w347,w342,w343,w344,w345,w348,w321,w320,w322,w324,w336],[w339,w327,w340,w328,w330,w341,w331,w319,w323,w325,w326,w316,w307,w304,w312,w313],[w305,w329,w308,w332,w333,w334,w335,w309,w317,w318,w299,w300,w301,w302,w306,w310],[w311,w303,w314,w315,0x1100550011005500,0xc0c00000f3f33333,0xf0f0000033333333,0x550033007700,0x55555511555555,w294,0xffff0f0f00000000,0xf0f5f5f3f3f7f7f,0xffff111100000000,0xf0f00000f3f33333,0x11ff11ff,0xff000000ff330000],[0xff00ff0033003300,0xff00ff0033333333,0xffff0000ffff2222,0xffff0000ffff3300,0x333333ff,0x33337777,0x33773377,0xffff0000ffff33ff,0x55005533773377,0x303030303330333,0xffff0f0fffff0fff,0xd0d0d0d0d0d0d0d0,0xdddd0000dddd0000,0xdddddddd00000000,0xdddddddd11111111,0x1111111111ff11ff],[0xffff1111ffff3333,0x1155115533ff33ff,0x88888888bbbbbbbb,0xa0a0a0a080008000,0xaaa0aaa0aa80aa80,0xaaaaaaaa33333333,0xeeee0000eecc0000,0xeeeeeeeeaa00aa00,0xffffaaaaaa00aa00,0xeeccaa00aa00aa00,0xeeeeeeee88888888,0xf0f0f0f0c080c080,0xf0f0f0f0c0c0c000,0xffa0ffa0ff80ff80,0xf0f0f0f0e000e000,0xf0f0f0f0e0c0e0c0],[0xfafa0000faaa0000,0xfcfc0000fccc0000,0xff00aa00ee00aa00,0xffaaaaaaeeaaaaaa,0xffff0000cc880000,0xffff0000ee000000,0xffff0000eecc0000,0xffffaa88aa88aa88,0xffffaaaa88888888,0xffffff0088888800,0xffffff8888888888,0xffaaff00ff88ff00,0xffffff00ff88ff00,0xeeeeaaaaeeaaaaaa,0xffeeffaaff00ff00,0x33330000],[0xffffffff11111111,0x1155115511551155,0xa0a0a0a080808080,0xaaaa000088880000,0xaaaa0000aa000000,0xcccc0000cc000000,0xeeaaeeaa00000000,0xeeaaeeaacc00cc00,0xeecccccceecccccc,0xeecceecccccccccc,0xeeee000000000000,0xeeeecccc00000000,0xeeeecccccccccccc,0xffeeffeeff00ff00,0xeeeeeeeeee00ee00,0xfff0fff0ffc0ffc0],[0xfffff0f0ffffc0c0,0xfcfcfcfcfcccfccc,0xff00ff0088008800,0xffaa000000000000,0xffaaaaaa00000000,0xffaaffaacc88cc88,0xffcc000000000000,0xffcccccc00000000,0xffcccccccccccccc,0xffccff00cccc0000,0xffeeffeeaaaaaaaa,0xffff888888888888,0xffffcc00cc00cc00,0xffffffff88008800,0xffffffff88880000,0xffffffffaa000000],[0xffffffffcc000000,0xffffffffcc88cc88,0xffffffffcccc8888,0xffffffffcccccc00,0xffffffffee00ee00,0xffaaff00ff00ff00,0x8800880088008800,0xaa000000aa000000,0xaa00aa0000000000,w76,0xaaaaaaaaaaaa0000,0xcc00cc0000000000,0xffffccccffff0000,w162,w90,w63],[0xffffffffaaaa0000]]
def ZtD : List Zi := Zl Ze 512 5 [0x1c380911029,0xd0a8402155,0xc0e1c02269,0xc0e1c0226d]
set_option maxHeartbeats 0 in
lemma ZbR : Zd Zg ZtD := capStep (ZdE Zg) (Zk 230 0 0 (Zb Zh 1 (unW 1583 1))) (by decide +kernel)
def Zhh : List Zi := Zl Ze 512 6 [0x38080a0900a19,0x1864120108829,0x38080a0911029,0x781c0a0911029,0x301c380411029,0x38080a090e829,0x38080a0924029,0x3808380900829,0x781c380900829,0x22808160900829,0x17808160900829,0x385c160900829,0x781c160900829,0x3808920900829,0x38082a0900829]
set_option maxHeartbeats 0 in
lemma ZnA : Zd Zg Zhh := capStep ZbR (Zk 230 4 0 (Zb Zh 8 (unW 0xc11df93f62f62f93f62f93f2b 2))) (by decide +kernel)
def Zhi : List Zi := Zl Ze 512 6 [0x3808ac0900829,0x390c0a0900829,0x598080a0900829,0x39280a0900829,0x79140a0900829,0x38080ab400829,0x3808167800829,0x3808161a00829,0x3808163b00829,0x1808320e04829,0x3808160e04829,0x38080a0e0d029,0x3808160e02029,0x18083cb5020b1,0x18083c0e020b1]
set_option maxHeartbeats 0 in
lemma ZnB : Zd Zg Zhi := capStep ZbR (Zk 230 4 0 (Zb Zh 8 (unW 0x41dfc31df2bc31dfc11dfde0df7a0dfcf0df 3))) (by decide +kernel)
def Zhj : List Zi := Zl Ze 512 6 [0x180826b60206d,0x1808260e0206d,0x181c3c04111a5,0x18180a042ab95,0x18180a8402155,0x18080a8502155,0x181c040502155,0x181c04050221d,0x181c040502269,0x183c0e0502269,0x181c04050226d,0x183c0e050226d,0x18083c0400add,0x38080a0900a21,0x200e1c0488a]
set_option maxHeartbeats 0 in
lemma ZnC : Zd Zg Zhj := capStep ZbR (Zk 230 4 0 (Zb Zh 6 (unW 0xcd1b1b93f1bfd 1))) (by decide +kernel)
def Zhk : List Zi := Zl Ze 512 6 [0x19a826043c805,0x1808161373005,0x3808161a04805,0x401c04055c005,0x380816040d005,0x401c040b0d005,0x1830040b0d005,0x411404050d005,0x40bc04050d005,0x18fc04050d005,0x401c2e050d005,0x403c0e050d005,0x401c04055c805,0x18083cba02005,0x1808267a02005]
set_option maxHeartbeats 0 in
lemma ZnD : Zd Zg Zhk := capStep ZbR (Zk 230 4 0 (Zb Zh 4 (unW 0xc11dfc31df28f0 1))) (by decide +kernel)
def Zhl : List Zi := Zl Ze 512 6 [0x1808d69c02005,0x102c26e702005,0x400c04133d005,0x401c040b3d005,0x18091213021e5,0x401c040507069,0xc0c1c5d812,0xc0e1c4e812,0xc0e1c4f012,0xd0a842d012]
set_option maxHeartbeats 0 in
lemma ZnE : Zd Zg Zhl := capStep ZbR (Zk 230 4 0 (Zb Zh 10 (unW 0xfbfb1cc31df28f28f4fbdf4a0dfa03df0 3))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZtE : List Zi := ((Zhh ++ Zhi) ++ (Zhj ++ (Zhk ++ Zhl)))
set_option maxRecDepth 16384 in
lemma ZN : Zd Zg ZtE := (Za (Za ZnA ZnB) (Za ZnC (Za ZnD ZnE)))
def Zhm : List Zi := Zl Ze 512 7 [0x8038080a090096d,0x3030080a0900a19,0x6038080a0400a19,0x7010141201051ed,0x701014120105229,0x701014120108829,0x310014120108829,0x303064080108829,0x6038080a0411029,0xf0301c0a0411029,0x701014120119029,0x3030080a090e829,0x6038080a040e829,0x3030080a0924029,0x6038080a0424029]
set_option maxHeartbeats 0 in
lemma ZnF : Zd Zg Zhm := capStep ZN (Zk 230 70 0 (Zb Zh 25 (unW 0x93f1b093fa7f072f0e1b93f2b0b650001ff3b4df97fcd44ff21df44f34f93f050001ff0f61dfd9f 5))) (by decide +kernel)
def Zhn : List Zi := Zl Ze 512 7 [0x701014123c00829,0x30102c267c00829,0x701014340900829,0x70102c080900829,0x2f01014080900829,0x7010141c0900829,0x7010142c0900829,0x30102c260900829,0x1808320900829,0x3808160900829,0x603808160900829,0x303808160900829,0x803808160900829,0x306008160900829,0x316808160900829]
set_option maxHeartbeats 0 in
lemma ZnG : Zd Zg Zhn := capStep ZN (Zk 230 70 0 (Zb Zh 46 (unW 0x1d2b1d01bf9f01b1de3fa8f1d02fa50001ff44f65f55ff61df0e0a8f0960001ffcde6f2b0054f1d03a0dfdbf1eedfdbfbb4df54fe9f51fc60001ff28f1d03a0df36ff21df 9))) (by decide +kernel)
def Zho : List Zi := Zl Ze 512 7 [0x308008160900829,0x30305c160900829,0x303008920900829,0x3030082a0900829,0x303008ac0900829,0x7010e40a0900829,0x30310c0a0900829,0x73e8080a0900829,0x7158080a0900829,0x70b8080a0900829,0x7118080a0900829,0x45038080a0900829,0x24038080a0900829,0xf038080a0900829,0x18038080a0900829]
set_option maxHeartbeats 0 in
lemma ZnH : Zd Zg Zho := capStep ZN (Zk 230 70 0 (Zb Zh 25 (unW 0xacedf60f1a8ff60001ff33edf1c4a0df2c4df13b4dfa8f62f1be35dfa8fe31df1b575df1b575dfadcb1be2f 6))) (by decide +kernel)
def Zhp : List Zi := Zl Ze 512 7 [0x44038080a0900829,0x21038080a0900829,0x4b038080a0900829,0x3228080a0900829,0x8228080a0900829,0xbc030080a0900829,0x178080a0900829,0x8178080a0900829,0x3120080a0900829,0x31f8080a0900829,0x31d0080a0900829,0x200080a0900829,0x3031280a0900829,0x385c0a0900829,0x80385c0a0900829]
set_option maxHeartbeats 0 in
lemma ZnI : Zd Zg Zhp := capStep ZN (Zk 230 70 0 (Zb Zh 46 (unW 0x450001ff06f1e1990df1c50001ff0e0a8f09096bdbf6b00af6b33edfebf0af0e911fdf99360df91e6f1ebf4a0df06f14a0df7d43f7d1b8f1cc1fdbf 8))) (by decide +kernel)
def Zhq : List Zi := Zl Ze 512 7 [0x31685c0a0900829,0x30805c0a0900829,0x781c0a0900829,0x80781c0a0900829,0x183c0a0900829,0x18a00a0900829,0x3030080ab400829,0x303008167800829,0x8038080a7800829,0x701014081a00829,0x303008161a00829,0x8038080a1a00829,0x3060080a1a00829,0x303008163b00829,0x38080a3b00829]
set_option maxHeartbeats 0 in
lemma ZnJ : Zd Zg Zhq := capStep ZN (Zk 230 70 0 (Zb Zh 55 (unW 0xe1a8f11760df11b18a0df260001ff175f28f1be55df128f93f128f1b81ff21df0e010091090e011e09109450001ffd9f60f2e1c8f1a3f6a0df191ac 8))) (by decide +kernel)
def Zhr : List Zi := Zl Ze 512 7 [0x3038080a3b00829,0x8038080a3b00829,0x3060080a3b00829,0x601014d80400829,0x7010141c0400829,0x20584cc60400829,0x70102c260400829,0x603808380400829,0xf0301c380400829,0x701094160400829,0xc03808160400829,0x2d03808160400829,0x1003808160400829,0x64f808160400829,0x622808160400829]
set_option maxHeartbeats 0 in
lemma ZnK : Zd Zg Zhr := capStep ZN (Zk 230 70 0 (Zb Zh 25 (unW 0xe3fe55df40ff2f1d2b1da8fcccd62fa40001ff62f63cdf1deb0df63cdf1deb0dff9f11eedf185f1af 6))) (by decide +kernel)
def Zhs : List Zi := Zl Ze 512 7 [0x2f03008160400829,0xf0301c160400829,0x603808920400829,0x6038082a0400829,0x603808ac0400829,0x7012800a0400829,0x7012f40a0400829,0x7011700a0400829,0x60390c0a0400829,0x72e8080a0400829,0x3f038080a0400829,0x3a038080a0400829,0x6598080a0400829,0xc228080a0400829,0x2f060080a0400829]
set_option maxHeartbeats 0 in
lemma ZnL : Zd Zg Zhs := capStep ZN (Zk 230 70 0 (Zb Zh 15 (unW 0x6b8c0df91b0e11ba8fa8f62fa8f0e1bcbe2f 3))) (by decide +kernel)
def Zht : List Zi := Zl Ze 512 7 [0x6038d80a0400829,0x6039280a0400829,0xf1681c0a0400829,0xf0801c0a0400829,0xf031140a0400829,0xa1178180a0400829,0x6038080abe00829,0x603808164c00829,0x303008160e04829,0x38080a0e04829,0x8038080a0e04829,0x3168080a0e04829,0x3080080a0e04829,0x3100080a0e04829,0x3080080a1604829]
set_option maxHeartbeats 0 in
lemma ZnM : Zd Zg Zht := capStep ZN (Zk 230 70 0 (Zb Zh 34 (unW 0xbb4dffbf9fbe75df9fbf12bfbfd8ff6f1e11eedf144ffbf11bcc40fe75dfcbe55df191b7c0df11ac27f9 6))) (by decide +kernel)
def Zhu : List Zi := Zl Ze 512 7 [0x3030080a0e0d029,0x6010141c6c02029,0x303008160e02029,0x38080a0e02029,0x3038080a0e02029,0x8038080a0e02029,0x3060080a0e02029,0x3168080a0e02029,0x10038080a1602029,0x603808820400919,0x303014080108afd,0x303014080126ba1,0x8018080a0900939,0x306008160400939,0x303008160400939]
set_option maxHeartbeats 0 in
lemma ZnN : Zd Zg Zhu := capStep ZN (Zk 230 70 0 (Zb Zh 23 (unW 0x15edf15edf519d4df12bfbf1193f1e11eedf1144f91b40f97ffbf285df 4))) (by decide +kernel)
def Zhv : List Zi := Zl Ze 512 7 [0x8038080a0400939,0x3140300a0400939,0x3140180a0400939,0x3060080a1602139,0x301014080900935,0x8018080a0900935,0x303008160400935,0x3038080a0400935,0x8038080a0400935,0x3060080a0400935,0x3600180a0400935,0x3030080a1602135,0x3060080a0400b05,0x3030080a0400b05,0x3060080a0400ba5]
set_option maxHeartbeats 0 in
lemma ZnO : Zd Zg Zhv := capStep ZN (Zk 230 70 0 (Zb Zh 9 (unW 0x9501ef3b4df9501ef3b4dfe61dfe61df15edf95edf95edf 3))) (by decide +kernel)
def ZdP : List Zi := Zl Ze 512 7 [0x18083c0400b09,0x303008260400a89,0x1808260400a89,0x30102c260400b0d,0x303008160400b0d,0x30107808010a0b1,0x3010780801620b1,0x3010780801458b1,0x30107808011b8b1,0x3010780801090b1,0x301078086d008b1,0x301078088c008b1,0x303008088c008b1,0x3010780809008b1,0x301078080d008b1]
set_option maxHeartbeats 0 in
lemma ZkU : Zd Zg ZdP := capStep ZN (Zk 230 70 0 (Zb Zh 31 (unW 0x4e8f75f575df025edf4260001ff02f933dfc81df4bd575dfbd4bd938df4bde61df407f00f211efbb00e211efbd 6))) (by decide +kernel)
def ZdQ : List Zi := Zl Ze 512 7 [0x301078c604008b1,0x3038083c04008b1,0x3030082a0e020b1,0x30104c087c0086d,0x801808267c0086d,0x30104c08090086d,0x80180826090086d,0x80380816090086d,0x33f00816ea0086d,0x30104c080d0086d,0x30104d46040086d,0x30104cc6040086d,0x80104cc6040086d,0x30122426040086d,0x30109426040086d]
set_option maxHeartbeats 0 in
lemma ZkV : Zd Zg ZdQ := capStep ZN (Zk 230 70 0 (Zb Zh 29 (unW 0x15edf1b1daccdf02c4df9601ef1d9a0df1d1d1b1d2af0460001ffcd1d038f025edf0e8f75f64f4accdf4 6))) (by decide +kernel)
def ZdR : List Zi := Zl Ze 512 7 [0x3010a426040086d,0x30380826040086d,0x80380826040086d,0x33f00826040086d,0x30800826040086d,0x3031a826040086d,0x19a826040086d,0x3030098a040086d,0x7e7580816040086d,0x303008160e0206d,0x3030091a0400a91,0x18091a0400a91,0x3011ac0809009b9,0x30301c3804111a5,0x3038083c04009a5]
set_option maxHeartbeats 0 in
lemma ZkW : Zd Zg ZdR := capStep ZN (Zk 230 70 0 (Zb Zh 22 (unW 0xc43df4c45df460001ff1e0dfc43df0e23df64f0bde3f1c0df1d0e0da0001ff1c0df9a0df1d0c43df 5))) (by decide +kernel)
def ZdS : List Zi := Zl Ze 512 7 [0x30781c3c04009a5,0x303008160400bb1,0x8038080a090087d,0x31d03004050207d,0x3030080a090e9bd,0x3030080a0d0e9bd,0x3030080a09009bd,0x3030080a0d009bd,0x3030080a09088c1,0x3080080a09008c1,0x3030080a3b008c1,0xed030080a04008c1,0x3030080a0e020c1,0x3120180405020c1,0x30305c0a0447099]
set_option maxHeartbeats 0 in
lemma ZkX : Zd Zg ZdS := capStep ZN (Zk 230 70 0 (Zb Zh 11 (unW 0x91ecdf9b4df0fd9b4df0fda4cdfc43df38f 3))) (by decide +kernel)
def ZdT : List Zi := Zl Ze 512 7 [0x307814080900899,0x8038080a0900899,0x303008160400899,0x33038080a0400899,0x8038080a0400899,0x3060080a0400899,0x30385c0a0400899,0x30781c0a0400899,0x3078141c0404899,0x8038080a0e04899,0x30305c0a5e02099,0x303008160e02099,0x33038080a0e02099,0x8038080a0e02099,0x3060080a0e02099]
set_option maxHeartbeats 0 in
lemma ZkY : Zd Zg ZdT := capStep ZN (Zk 230 70 0 (Zb Zh 0 (unW 0 0))) (by decide +kernel)
def ZdU : List Zi := Zl Ze 512 7 [0x30385c0a0e02099,0x30781c0a0e02099,0x3030080a040e955,0x3030080a0400955,0x3030080a0404955,0x3030080a5a02155,0x1818040502155,0x3030080a0404a1d,0x3030080a8f0221d,0x181804050221d,0x3030080a0400b19,0x3030080a0e02319,0x3030082a0400add,0x1864080909046,0x400c320900846]
set_option maxHeartbeats 0 in
lemma ZkZ : Zd Zg ZdU := capStep ZN (Zk 230 70 0 (Zb Zh 27 (unW 0x750001ff01ecdf93cdf9b4df460f1b0311ef690df55fd0311efe25df0311ef1bfd1b1b46ffd0cfe25dffd3b4dffd 6))) (by decide +kernel)
def ZdV : List Zi := Zl Ze 512 7 [0x18198e0400846,0x1830c00400846,0x1830320400846,0x3030080a0900a21,0x6038080a0400a21,0x181838041508a,0x181c38040488a,0x401c04050488a,0x403c0e050488a,0x181c381e0208a,0x138180e1c0208a,0x40180e1c0208a,0x195c0c1c0208a,0x18900c1c0208a,0x1830c00400986]
set_option maxHeartbeats 0 in
lemma Zla : Zd Zg ZdV := capStep ZN (Zk 230 70 0 (Zb Zh 21 (unW 0xd8fb3fc45df64fc5cdfaccdf0750001ff07f650001ff860001ff0accdf0cbc45df51f93f3af72fdf72fdf 6))) (by decide +kernel)
def ZdW : List Zi := Zl Ze 512 7 [0x1818186002186,0xc186002186,0x1380c0c190204a,0x401c040504876,0x401c040504922,0x8038080a091e005,0x3140300a041e005,0x3140180a041e005,0x30300808a536805,0x3010543c0436805,0x18083c0436805,0x30300826043c805,0x180826043c805,0x303008161a04805,0x38080a1a04805]
set_option maxHeartbeats 0 in
lemma Zlb : Zd Zg ZdW := capStep ZN (Zk 230 70 0 (Zb Zh 24 (unW 0x1e1e31dffbf1dbfcbe75dfd60001ff3cbb4af0dd0df0ebd00f61df1b60f004 4))) (by decide +kernel)
def ZdX : List Zi := Zl Ze 512 7 [0x8038080a1a04805,0x301065380404805,0x1864bc0404806,0x1380c320404806,0xc323404806,0x401c041c04806,0x403c0e1c04806,0x40bc040b04806,0x401c2e0b04806,0x403c0e0b04806,0x401c044904806,0x401c041504806,0x401c045604806,0x401c860504806,0x4801c040504806]
set_option maxHeartbeats 0 in
lemma Zlc : Zd Zg ZdX := capStep ZN (Zk 230 70 0 (Zb Zh 25 (unW 0xc8f3e1bcbc50001ffe23df06fd8fe23df0e09b4df08b0493cdf7e23df04b2b43fd4f5af 5))) (by decide +kernel)
def ZdY : List Zi := Zl Ze 512 7 [0x401c940504806,0x80181804055c005,0x30300816040d005,0x38080a040d005,0x3038080a040d005,0x8038080a040d005,0x3060080a040d005,0x801818040b0d005,0x80301c04050d005,0x80181c04050d005,0x401c04050d005,0x183004050d005,0x80183004050d005,0x8018b404050d005,0x80184004050d005]
set_option maxHeartbeats 0 in
lemma Zld : Zd Zg ZdY := capStep ZN (Zk 230 70 0 (Zb Zh 39 (unW 0x1bcb928f28f012f12cedf991dbfe31dfc0ffb28f1dbf011b1b10125edf93f028f25edf0e1e31df1dbf1b75f27f 6))) (by decide +kernel)
def ZdZ : List Zi := Zl Ze 512 7 [0x8018182e050d005,0x401c040b1d806,0x80181804055c805,0x13818320406806,0x1818323406806,0x3168080a0464005,0x3030082aba02005,0x303008167a02005,0x1808329c02005,0x3038080aa602005,0x1818326402006,0x30102ddc1302005,0x18194e1302006,0xd4e1302006,0x138180e1c02006]
set_option maxHeartbeats 0 in
lemma Zle : Zd Zg ZdZ := capStep ZN (Zk 230 70 0 (Zb Zh 28 (unW 0xc45df07b4df72fdfeb0df045cdf3a0df0a4cdf20b01b4b0e04b2b2becedf1b575df1bb7f060001ff97b0001ff 6))) (by decide +kernel)
def Zea : List Zi := Zl Ze 512 7 [0x195c0c1c02006,0x81681c040526005,0x803114040526005,0x801818040b3d005,0x801818040553005,0x31d0300405020f1,0x400c041907026,0x401c040b07026,0x801818040507069,0x18082a1e5a812,0x180816135b012,0x183c0c055d812,0x181c04054e812,0x183c0e054e812,0x181c04054f012]
set_option maxHeartbeats 0 in
lemma Zlf : Zd Zg Zea := capStep ZN (Zk 230 70 0 (Zb Zh 22 (unW 0xcd660001ffd7f660001ff4a0001ffcbb50001ff98a0001ffe75df1b1cfe23df4ba4cdf1bf8fc7f9e55df28f4 6))) (by decide +kernel)
def Zeb : List Zi := Zl Ze 512 7 [0x183c0e054f012,0x183c0c1c48812,0x181c040547812,0x18180a842d012,0x18080a852d012,0x181c04052d012,0x1808161307012,0x18082a1e07012,0x181c041c07012,0x183c0e1c07012,0x181c040b07012,0x401c040b07012,0x1830040b07012,0x181c041507012]
set_option maxHeartbeats 0 in
lemma Zlg : Zd Zg Zeb := capStep ZN (Zk 230 70 0 (Zb Zh 15 (unW 0xd8fc43dff9fc43df6c12f1b85f37fd50001ff38fe8fd7fe8f4c0001ff 4))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZtF : List Zi := ((((Zhm ++ Zhn) ++ (Zho ++ (Zhp ++ Zhq))) ++ ((Zhr ++ (Zhs ++ Zht)) ++ (Zhu ++ (Zhv ++ ZdP)))) ++ (((ZdQ ++ (ZdR ++ ZdS)) ++ (ZdT ++ (ZdU ++ ZdV))) ++ ((ZdW ++ (ZdX ++ ZdY)) ++ (ZdZ ++ (Zea ++ Zeb)))))
set_option maxRecDepth 16384 in
lemma Zp : Zd Zg ZtF := (Za (Za (Za (Za ZnF ZnG) (Za ZnH (Za ZnI ZnJ))) (Za (Za ZnK (Za ZnL ZnM)) (Za ZnN (Za ZnO ZkU)))) (Za (Za (Za ZkV (Za ZkW ZkX)) (Za ZkY (Za ZkZ Zla))) (Za (Za Zlb (Za Zlc Zld)) (Za Zle (Za Zlf Zlg)))))
def Zhw : List Zi := Zl Ze 512 8 [0x1003030080a090096d,0x60601014080d0096d,0x30300816040096d,0x1006038080a040096d,0x606060080a040096d,0x3060080a040096d,0x3030080a0400a19,0x3030080a0400bbd,0x606010141201051ed,0xc07010140801051ed,0x3030080a041e1ed,0x60601014120105229,0xc0701014080105229,0x60601014120108829,0xc0701014080108829]
set_option maxHeartbeats 0 in
lemma ZnP : Zd Zg Zhw := capStep Zp (Zk 230 344 0 (Zb Zh 90 (unW 0xbe0dfc3f6bad1dffbce0dfc3f6b9d1dfe10001ff6b2e0001ff53f250001ffe321ef09f6ba1ff52dff52df00e142df3b25225421ef410001fff52df6b53fce0001ff140001ff142df6ba1f6af74e5df4421ef3421ef700a3421ef82f503421ef700551b01f1e021b5c082f4e252095f0a0f4e2095f93f0e95f095f0ea0f4e26e0dfa0f402df 17))) (by decide +kernel)
def Zhx : List Zi := Zl Ze 512 8 [0x62003014080108829,0x3030080a042f829,0xc0701014080109029,0x60601014120119029,0xc0701014080119029,0x3030080a040e829,0x3030080a0424029,0x60601014123c00829,0xc0701014083c00829,0x3030080aa800829,0x60601014340900829,0x6060102c080900829,0x701014080900829,0x60701014080900829,0x100701014080900829]
set_option maxHeartbeats 0 in
lemma ZnQ : Zd Zg Zhx := capStep Zp (Zk 230 344 0 (Zb Zh 101 (unW 0x510001ff361df802df01d122f11f2261df702df1e1a3f144f2e1a10001ff10af1531df1d9602df13b0001ff810001ff40f22f40f0061df502df910001ff6b9e0001ff54ff8f100335c300593f6b0bf52df1b6b0b142df1b01f1e021b5c03e21b01f1e021b5c03e2020001ff6b0e0001ff150001ff6b050001ff95dfdf6b6b2e0001ff6b0056f6b5c00e21bc0f5 18))) (by decide +kernel)
def Zhy : List Zi := Zl Ze 512 8 [0x60c01014080900829,0x62d01014080900829,0x61001014080900829,0x606010141c0900829,0x606010142c0900829,0x303008160900829,0x100303008160900829,0x606010e40a0900829,0x6063e8080a0900829,0x606158080a0900829,0x6060b8080a0900829,0x606118080a0900829,0x38080a0900829,0x6038080a0900829,0x1006038080a0900829]
set_option maxHeartbeats 0 in
lemma ZnR : Zd Zg Zhy := capStep Zp (Zk 230 344 0 (Zb Zh 127 (unW 0x6b1ff0dfb02df6b116b0e15c16b116b11d1a3f66f144f1d144f1d11a3fcd5c144f1d1cc146f310001ff44f1ded0001ffb60001ff1cc46fae0df1d44f1d3f1dfcbb3fb50001ff1b22f01b00b301ef1b01f03c3fcb05c62f92f05c056df1b101dfa02df6c1b1c01f000f74f40f1b5c00fd20001ff4d0001ff40f301dfa1f2f1df1b0001ffa0fe10001ff922f3e0001ff196dff10001ff96b2e0001ff2cf196dfc10001ff22f43f54f122f01b2b954f10122f10461df902df 23))) (by decide +kernel)
def Zhz : List Zi := Zl Ze 512 8 [0x3038080a0900829,0x1003038080a0900829,0x8038080a0900829,0x3060080a0900829,0x1003060080a0900829,0x3003030080a0900829,0x8803030080a0900829,0x4203030080a0900829,0x9603030080a0900829,0x3168080a0900829,0x1003168080a0900829,0x3080080a0900829,0x1003080080a0900829,0x3100080a0900829,0x30305c0a0900829]
set_option maxHeartbeats 0 in
lemma ZnS : Zd Zg Zhz := capStep Zp (Zk 230 344 0 (Zb Zh 158 (unW 0xcd9109931b3cca90df346f90e003f0094f05c0e0010001ff6af0e321ef054fcb84f401df112dfd4f96b0260df260df3cf3201ef260df4cf8d0001ff6b260df54f91d301df3a0df012df1d96b03a0df3a0df3cf5c3a0df6b5c0001ff2b2b3a0df54f0b9c1f055ff50001ff9c1f2e5df084f385f97dcc48f196df902fd4ddf1d0201dff02df1d9101fe2f9099195c9d11df916b9a0dfe02df965fb3f460001fff6f44fcd060001ff1d1d72f5c1d37f710001ff2c0001ff711df1d65f4f1dfd21dfae1df0001dfc02df7af934f9044f0e91995c974f960f91d9f1d9 28))) (by decide +kernel)
def ZhA : List Zi := Zl Ze 512 8 [0x10030305c0a0900829,0x60601014087800829,0x1003030080a7800829,0x60601014081a00829,0x1003030080a1a00829,0x3030080a3b00829,0x1003030080a3b00829,0x3030080a9200829,0x60102c080d00829,0x6060102c080d00829,0xc01014080d00829,0x60c01014080d00829,0x62d01014080d00829,0x606010142c0d00829,0x6060101408c800829]
set_option maxHeartbeats 0 in
lemma ZnT : Zd Zg ZhA := capStep Zp (Zk 230 344 0 (Zb Zh 76 (unW 0x93f6421ef82f82f6b0df712df0e145fdf1101f11e2040f45fdf040f01f01e295f100335c3001b1cf21df412dffb1c1660df660df335c336b660df351b1bc21df33012dff8f1b2354ff8f91b81f3f8f1339a5f501df212df 11))) (by decide +kernel)
def ZhB : List Zi := Zl Ze 512 8 [0x3030080a7000829,0x3030080a9300829,0xc0701014980400829,0x60601014e20400829,0x606010141c0400829,0x601014700400829,0x60601014700400829,0x606010149e0400829,0xc07010142c0400829,0x6060102c260400829,0x30102c260400829,0x303008320400829,0x60601094160400829,0x606010a4160400829,0x603808160400829]
set_option maxHeartbeats 0 in
lemma ZnU : Zd Zg ZhB := capStep Zp (Zk 230 344 0 (Zb Zh 117 (unW 0x13fe2f01f1affcfb92fb30001ff40f5cfc1bcd960001ff53fa5f95f4e5df19f47f01f5c6b08421ef0002f6b005c0730001ff002b000b01f41f006af005c41f041f6f0df0e076fd12df00bbbb0001ff5cffc01b41f00f76f11510001ff1b0001ffbe5df2dcddf5010945fdf00e251bec0001ff32cf551134cf30b1954f11f7421ef19935c33b3b10035c300 18))) (by decide +kernel)
def ZhC : List Zi := Zl Ze 512 8 [0x60603808160400829,0x100603808160400829,0x60606008160400829,0x306008160400829,0x62d03008160400829,0x61003008160400829,0x7203008160400829,0x316808160400829,0x303008920400829,0x3030082a0400829,0x303008ac0400829,0x303009520400829,0x606011cc0a0400829,0x60c011940a0400829,0x606011940a0400829]
set_option maxHeartbeats 0 in
lemma ZnV : Zd Zg ZhC := capStep Zp (Zk 230 344 0 (Zb Zh 110 (unW 0x15c8af147f01f5c8af8af6b006b5c028c258f01f56f002540001ff5c0228c258f9421ef56f0e0540001ff5c0e0f321eff321ef0bd58f00a40001ff5c028c251af01f002540001ff5c022b01e26c01f00240f5c082f2f321ef295f1c72f3af3cf4cffc1af00f3cf2b1af01f0e02740001ff5c02e21affc0740001ff00f4af1b11f097f 17))) (by decide +kernel)
def ZhD : List Zi := Zl Ze 512 8 [0x7010940a0400829,0x607010940a0400829,0x1007010940a0400829,0x60c010940a0400829,0x62d010940a0400829,0x606012800a0400829,0x62d012800a0400829,0x606013c00a0400829,0x606012f40a0400829,0x606011700a0400829,0xc07010a40a0400829,0x60c010a40a0400829,0x62d010a40a0400829,0x606013c40a0400829,0x606013c80a0400829]
set_option maxHeartbeats 0 in
lemma ZnW : Zd Zg ZhD := capStep Zp (Zk 230 344 0 (Zb Zh 52 (unW 0x4e5df4c0df4e5df25c4e5dfac4e5dfcdfdf11f091b5c1b25c62f15c93f47f5c2bf0f47f25c15c2b147f01f25c166f5cd201ef11f05c1e10e5c111c0e0001ff3c0df 9))) (by decide +kernel)
def ZhE : List Zi := Zl Ze 512 8 [0x606011600a0400829,0xc07010e40a0400829,0x30310c0a0400829,0x606011fc0a0400829,0xc073e8080a0400829,0x606400080a0400829,0x6062e8080a0400829,0x6063a0080a0400829,0x606310080a0400829,0xc07158080a0400829,0x606408080a0400829,0x606238080a0400829,0xc07118080a0400829,0xc45038080a0400829,0xc038080a0400829]
set_option maxHeartbeats 0 in
lemma ZnX : Zd Zg ZhE := capStep Zp (Zk 230 344 0 (Zb Zh 66 (unW 0xe101f111d0e15c16c6b23f1c0df96b4c0001ff1b5c0df1cb44ddf194f33101f340001ff1c3f01fdcddf54e5df2c7f01f3101f31340001ff5c62f11f5cc7f001b5c082f1e2552137f5c5cdcddf5 10))) (by decide +kernel)
def ZhF : List Zi := Zl Ze 512 8 [0x60c038080a0400829,0x100c038080a0400829,0x4806038080a0400829,0x1e06038080a0400829,0x3006038080a0400829,0x8806038080a0400829,0x4206038080a0400829,0x9606038080a0400829,0x2d038080a0400829,0x62d038080a0400829,0x102d038080a0400829,0x10038080a0400829,0x610038080a0400829,0x1010038080a0400829,0x6064f8080a0400829]
set_option maxHeartbeats 0 in
lemma ZnY : Zd Zg ZhF := capStep Zp (Zk 230 344 0 (Zb Zh 75 (unW 0x13c1ff0f1b11fe9fb8fb7f53f53fa40001ff6b15c53f4cf07f6b53f1c31df1deb0df222df11f092b48fc1feb0dfeb0df1d6b15ceb0df6b2b2beb0df54f0b109f46f130001ff109f1b7fa20001ff1c0f09f1b11fa50001ff11cdfdff6f137f5c85f6bebf5dfdf5d0001ff1d11f09 14))) (by decide +kernel)
def Zec : List Zi := Zl Ze 512 8 [0x10064f8080a0400829,0x606228080a0400829,0x1006228080a0400829,0x606410080a0400829,0x62d060080a0400829,0x63a060080a0400829,0x610060080a0400829,0x72060080a0400829,0x606330080a0400829,0x3330080a0400829,0x6061a8080a0400829,0x31a8080a0400829,0x6063a8080a0400829,0x33a8080a0400829,0x2f030080a0400829]
set_option maxHeartbeats 0 in
lemma Zlh : Zd Zg Zec := capStep Zp (Zk 230 344 0 (Zb Zh 106 (unW 0x1bb0001ff5201efe60dfe60df38f6bb20001ff5ce60df82f6be60df5101f0e0195c010e21194f09319421ef0e0195c01008b1147f09310095c00e251193101f100e15c182f22d7f6b560001ff6b1c67f84fd11df57f622df16b096bbc0df91972f18a0001ff711df5c0df322df12d8f5c0df118d0001ff3 15))) (by decide +kernel)
def Zed : List Zi := Zl Ze 512 8 [0x62f030080a0400829,0x102f030080a0400829,0x624030080a0400829,0x63f030080a0400829,0x63a030080a0400829,0x67030080a0400829,0x667030080a0400829,0x40030080a0400829,0x640030080a0400829,0xbc030080a0400829,0x3798080a0400829,0x37a0080a0400829,0x3030f80a0400829,0x3030d80a0400829,0x3031280a0400829]
set_option maxHeartbeats 0 in
lemma Zli : Zd Zg Zed := capStep Zp (Zk 230 344 0 (Zb Zh 106 (unW 0x1b0001ff01f002050001ff002e27b0001ff01f0029001e2518c8c0e328c56b0094f6b5c02256b006b5c04cf0e211e023f5c082f1e254e5df09108421ef006cf6b05c0e022f14efdf1122f1a421ef5c1226b36f236cf57f56b36f2031b6bd40001ff5dfdf572ff9f4b0001ff09 14))) (by decide +kernel)
def Zee : List Zi := Zl Ze 512 8 [0x30305c0a0400829,0xf0301c0a0400829,0x60f0301c0a0400829,0x100f0301c0a0400829,0x628030300a0400829,0x3140300a0400829,0x3078180a0400829,0x3140180a0400829,0x3030080abe00829,0x303008164c00829,0x1006038080a4c00829,0x3060080a4c00829,0x3030080a0e04829,0x1003030080a0e04829,0x3030080a0e02029]
set_option maxHeartbeats 0 in
lemma Zlj : Zd Zg Zee := capStep Zp (Zk 230 344 0 (Zb Zh 145 (unW 0xfb1c1a1fa1f23f332cf33b3fa1f599cb751df3922df61f911ba1fa1f91b332cf361fa1f096df381f901f0e0295c029290af1a21dffb322dfda0001ff01f002450001ff5c022a0f36f0095c082f1e2011e010721df90e0100ce1df011e010fb90e01008b010e010721df90e010e0be1df11991a5fc60001ff11f9155f0e15b0001ff1e1d10001ff1b6cde0001ff6c0df1000e3008b 19))) (by decide +kernel)
def Zef : List Zi := Zl Ze 512 8 [0x1003030080a0e02029,0x610030080a1602029,0x3030080a0400bd5,0x3030080a0400bd9,0x3030080a0400bdd,0x60601014080109119,0x6060101408014a119,0x303008820400919,0x6038080a0400919,0x606038080a0400919,0xa006038080a0400919,0x606290080a0400919,0x3290080a0400919,0x37c0080a0400919,0x640030080a0400b25]
set_option maxHeartbeats 0 in
lemma Zlk : Zd Zg Zef := capStep Zp (Zk 230 344 0 (Zb Zh 67 (unW 0x32f0970072b0e00b19421ef0e017708b170193f11f071e177ac1b9421ef3e0bd05dcddf0511e0511f3b1460df460df3b11e0582f7d34cfbeddf13f1b1caf0001ff3 9))) (by decide +kernel)
def Zeg : List Zi := Zl Ze 512 8 [0x3030080a0400b25,0x3030080a0400afd,0x62f030080a0400b29,0x3030080a0400b29,0x606060080a0400939,0x63a060080a0400939,0x3060080a0400939,0x1003060080a0400939,0x1003030080a0400939,0x63f030080a0400935,0x3030080a0400935,0x1003030080a0400935,0x6063a0080a0400b2d,0x3030080a0400b2d,0x3030080a0400be5]
set_option maxHeartbeats 0 in
lemma Zll : Zd Zg Zeg := capStep Zp (Zk 230 344 0 (Zb Zh 87 (unW 0x2c3f0e9b095c0232f21bcb1b6c1c5201eff60df13f2f2f2a7ffbe2f9c0df1bcbcd9af57fcb1b61f9af57f0b6c5201ef9c0df0b9af57f9af28af9af1b29af57f92f9af9af4efdf022f6ba421ef5c0241fc421ef090b421ef0e0861dfb421ef0054efdf022f6ba421ef5c0225 14))) (by decide +kernel)
def Zeh : List Zi := Zl Ze 512 8 [0x3030082a0400be9,0x3030082a0400b09,0x303008160400a89,0x6060105408010a0b1,0x606010540801458b1,0x6060105408011b8b1,0x606010540801090b1,0x60601054086d008b1,0x30300808a5008b1,0x606010540809008b1,0x60601054080d008b1,0x3010543c04008b1,0x3030083c04008b1,0x18083c04008b1,0x606038082a04008b1]
set_option maxHeartbeats 0 in
lemma Zlm : Zd Zg Zeh := capStep Zp (Zk 230 344 0 (Zb Zh 132 (unW 0xf3f41bbd0df4cd0df3c1bcd0df462f01c400cb3c1c4cd0df62f1b0210001ff3c0404009e0001ff23f041c56f56f44bd0df42521ef41bcc41baaf40bd03c42e0510001ff44e0001ff1bab0df94f1b7cf412fd81df812df56f0ab0dfb10001ff2521efaaf00baf1baafbd01b68f4aafbd1b56faafbdcb1521ef4bde20001ffe7f4aaf5d0001ff2b1b1b000521ef000521efbb56f2bc71dfbd00aaf00aafbd56f062f5c845df0e421ef0e0bd 22))) (by decide +kernel)
def Zei : List Zi := Zl Ze 512 8 [0x37d8082a04008b1,0x6060102c08090086d,0x10030300816090086d,0x6060102c080d0086d,0x6060102c26040086d,0x30102c26040086d,0x30300826040086d,0x10030300826040086d,0x180826040086d,0x80180826040086d,0x6060109416040086d,0x606010a416040086d,0x6060380816040086d,0x10060380816040086d,0x6060600816040086d]
set_option maxHeartbeats 0 in
lemma Zln : Zd Zg Zei := capStep Zp (Zk 230 344 0 (Zb Zh 115 (unW 0x5d5de2ffc74ffcf3f01bfc32f1b2521ef47fcb2521ef0001f81f005cb8f0bb0e0bb0cc3cd4ff0f01b0c0f0e0d4f3cbb0bb12fbb0bb3c0e0c20001ff005d0001ffbb005df0ffcd4f00f3ccb023ffcf2f2521ef0e3f40f1bbb0521efd20001ff08cf03c3e0bb0bb00cb40f1b00f191df00f422dfd60001ff7cf040fa00001ff912df43ccd0df403521ef400421ef00bd 18))) (by decide +kernel)
def Zej : List Zi := Zl Ze 512 8 [0x30600816040086d,0x67e0300816040086d,0x6100300816040086d,0x33f00816040086d,0x303008820400a91,0x30300808aa009b9,0x3010640809009b9,0x60601064080d009b9,0x303008d604009b9,0x606038083804009a5,0x60f0301c3804009a5,0x6070101408090087d,0x1003030080a090087d,0x60601015560d0087d,0x606118080a0d0087d]
set_option maxHeartbeats 0 in
lemma Zlo : Zd Zg Zej := capStep Zp (Zk 230 344 0 (Zb Zh 119 (unW 0x17fa0f600001ffa0f3af0001ff0010001ff211f20b0b2f0001ff32ff3fcbb5ffbf3f32f4cbb5fe66df32f3d0df17f7521ef2b3d0df5521ef093f3d0df4b2b5521ef02b2b32f8b0df44b0c00001ff5521ef0a2fa2f004b06521efaa0df04b2b5521ef2b006f29f00b06521ef00e4baa0df0e4b5521ef2b5521ef4b4b2b3c1bcb02521ef00521ef0bd60f3c5de2f03521efe3f01421ef00bb1c1bfc5dd91df00f4521ef03c5d5d02521ef00521ef0bb 22))) (by decide +kernel)
def Zek : List Zi := Zl Ze 512 8 [0x1003030080a0d0087d,0x8030080a0d0087d,0x303009f8040087d,0x301015fa040087d,0x60601015fc040087d,0x60601015fe040087d,0x30300816040087d,0x3030082a040087d,0x606238080a040087d,0x1006038080a040087d,0x606060080a040087d,0x3060080a040087d,0x31a8080a040087d,0x6203030080a040087d,0x6603030080a040087d]
set_option maxHeartbeats 0 in
lemma Zlp : Zd Zg Zek := capStep Zp (Zk 230 344 0 (Zb Zh 65 (unW 0x211f3300a0f9521ef0e0a0f1b9521ef205ba1df356f09521ef001ea0f9521ef226250022a0f2642f6c421ef02a0f196dfa0f2a0f2a0fa0f642f68521efe66df217f20301f32a0f 9))) (by decide +kernel)
def Zel : List Zi := Zl Ze 512 8 [0x3030f80a040087d,0x3030d80a040087d,0x30305c0a040087d,0x60f0301c0a040087d,0x3078180a040087d,0x3030080a040e9bd,0x3030080a04009bd,0x3030080a0400c01,0x3030080a04088c1,0x606010140809008c1,0x606010145c09008c1,0x3030080a09008c1,0x60601014080d008c1,0x606010145c0d008c1,0x606010150604008c1]
set_option maxHeartbeats 0 in
lemma Zlq : Zd Zg Zel := capStep Zp (Zk 230 344 0 (Zb Zh 88 (unW 0x91c2290995c91b61f9242f242f20cc42f0e01b2cf04421ef00582f0e50050e01b1b5c082ffd0e6bc5df69521ef620e01bda1df5c082ffd0e6bc5df69521ef621e0a0fc521ef00f3f8b0a0fb521ef00a0fa521ef6d3f1e39521ef6 12))) (by decide +kernel)
def Zem : List Zi := Zl Ze 512 8 [0x606010147004008c1,0x606010940a04008c1,0x606010a40a04008c1,0x606038080a04008c1,0x701030080a04008c1,0x6ac030080a04008c1,0x610030080a04008c1,0xe403030080a04008c1,0x3003030080a04008c1,0x8403030080a04008c1,0x3030d80a04008c1,0x60701014080900899,0x1003030080a0900899,0x3038080a0400899,0x6603030080a0400899]
set_option maxHeartbeats 0 in
lemma Zlr : Zd Zg Zem := capStep Zp (Zk 230 344 0 (Zb Zh 45 (unW 0xcb61f517f1c2b1c0b0b8b0e0b1b3fb6c22f6cfbf0f0b0b099b06f3f968f82f1b6c996c9d521eff3f096b1df32f47f5c 6))) (by decide +kernel)
def Zen : List Zi := Zl Ze 512 8 [0x1003030080a0400899,0x30305c0a0400899,0x607010141c0404899,0x1003030080a0e04899,0x3038080a0e02099,0x6603030080a0e02099,0x1003030080a0e02099,0x30305c0a0e02099,0x3030080a0400c09,0x3010543c0400852,0x801818041900852,0x80301c040b00852,0x801818041500852,0x80801c040500852,0x8018d4040500852]
set_option maxHeartbeats 0 in
lemma Zls : Zd Zg Zen := capStep Zp (Zk 230 344 0 (Zb Zh 56 (unW 0xa30001ffe7f400e521ef5560f39f8b61f8b38b1bcbcd535cb61f517f1c2b0b0b8b0bcc0b0b1b3fb0bcd22f6cfb7d92f39f8b23f8b38b1bcbab1df355 8))) (by decide +kernel)
def Zeo : List Zi := Zl Ze 512 8 [0x817818040500852,0x820018040500852,0x8018a0180500852,0x80183c0c0500852,0x8018a00c0500852,0x3030080a0400c0d,0x3010543c0400b12,0x303008820400c12,0x3010543c0400a2e,0x310014080909046,0x1818320409046,0x1864080900846,0x8038080a0900846,0x8018800a0900846,0x303064080d00846]
set_option maxHeartbeats 0 in
lemma Zlt : Zd Zg Zeo := capStep Zp (Zk 230 344 0 (Zb Zh 59 (unW 0xbfb23fc12dfce0df5d1df0be0dfc3fda0001ff9321ef2b1b2b2bd50001ff2b00bfb9321efcb07b7f2b2bd60001ff7b7b0b4ddfa3f7b9321ef82f47b41d0001ff3fddfb4ddfbc5df41b745df40521ef9c5df0281dfb49df41bbbba0ff521ef5 12))) (by decide +kernel)
def Zep : List Zi := Zl Ze 512 8 [0x30301c380400846,0x801818320400846,0x310018160400846,0x3140300a0400846,0x3100300a0400846,0x3660180a0400846,0x3030080a2e04846,0x3030080a2e06846,0x3030080a8302046,0x3030080acd02046,0x3030080a0400a21,0x30305c0a0e0223a,0x3030080a4f0233a,0x3030080a38021da,0x1818040b02416]
set_option maxHeartbeats 0 in
lemma Zlu : Zd Zg Zep := capStep Zp (Zk 230 344 0 (Zb Zh 41 (unW 0x1e029321efd50001ffc3f1bbbbb8a0001ff5cbb2536ddffd049ffd9c0001ff3fddf210001ff6c01b1b9301ef6d1df9301efde0dfcb1b530001ff7b0f3f7bfb94f122df9301ef 9))) (by decide +kernel)
def Zer : List Zi := Zl Ze 512 8 [0x32b8180405021a2,0x3010543c04008de,0x30301c38040088a,0x3030080a041508a,0x3078180a041508a,0x3038080a040488a,0x30781c0a040488a,0x18180e1c0208a,0x270301c04050208a,0x80301c04050208a,0x32b81804050208a,0x27078180e050208a,0x8078180e050208a,0x30795c0c050208a,0x3078900c050208a]
set_option maxHeartbeats 0 in
lemma Zlv : Zd Zg Zer := capStep Zp (Zk 230 344 0 (Zb Zh 60 (unW 0xc3f1b2e1dffe0df1c6cf3f0e1df449fee0df77ff3f3cff3f4462f6c01e0df60f1b012f6c4c0f7b6ce20001ff011f03d0001ff4e20001ff22f11f24d0001fff3ff20001ff9c0001ff48bf3f4340001ff7bfb94f122df481dfb49df94f00f3f49f 12))) (by decide +kernel)
def Zes : List Zi := Zl Ze 512 8 [0x3140300a0400986,0x303030040502186,0x1830040502186,0x314018180502186,0x18a0180502186,0x80181804050697e,0x1818040b0217e,0x183004050217e,0x30106408090084a,0x3010543c040084a,0x30300882040084a,0x3030080a5e0204a,0x3030080a640204a,0x30333c04050204a,0x32b81804050204a]
set_option maxHeartbeats 0 in
lemma Zlw : Zd Zg Zes := capStep Zp (Zk 230 344 0 (Zb Zh 34 (unW 0xb4ddf36ddfb4ddfb4ddf36ddffd68f0130001ff68f409cf68f7af40e094f001b0e0401b0e02044e1dfc3f 6))) (by decide +kernel)
def Zet : List Zi := Zl Ze 512 8 [0x27018800c050204a,0x3030080a0400c19,0x303008820400a52,0x3290080a0400a52,0x8038080a09008ca,0x3140300a04008ca,0x3030080a0e020ca,0x3030080a4f020ca,0x18188605020ca,0x31d0300405020ca,0x3120180405020ca,0x31d0180405020ca,0x3030080a0415076,0x3038080a0404876,0x3030080a7704876]
set_option maxHeartbeats 0 in
lemma Zlx : Zd Zg Zet := capStep Zp (Zk 230 344 0 (Zb Zh 41 (unW 0x540001ff07cffd4330001ff22f11f2532df459af57f49f49f9af57f49f082f9b9bfd00f0dfe7fa5f0095fbb95cbb0621ef282f582f7e1df 7))) (by decide +kernel)
def Zeu : List Zi := Zl Ze 512 8 [0x801818040504876,0x27030080a0406876,0x3030080a7706876,0x3030080a044a876,0x3030080a042c876,0x3030080b0702076,0x3030080a5a02076,0x3030080a3802076,0x3030080b0802076,0x1818040b02076,0x1818720502076,0x270301c040502076,0x80301c040502076,0x3032b4040502076,0x303030040502076]
set_option maxHeartbeats 0 in
lemma Zly : Zd Zg Zeu := capStep Zp (Zk 230 344 0 (Zb Zh 25 (unW 0x442f0df2aff3f4059b1e02d7f4fd044cffdea1dfbc5df1f0df8e1df0 4))) (by decide +kernel)
def Zev : List Zi := Zl Ze 512 8 [0x1830040502076,0x384818040502076,0x801818040504922,0x1818040b02122,0x1818720502122,0x80301c040502122,0x303030040502122,0x1830040502122,0x1003030080a091e005,0x60601014080d1e005,0x30300816041e005,0x6063e8080a041e005,0x1006038080a041e005,0x606060080a041e005,0x3060080a041e005]
set_option maxHeartbeats 0 in
lemma Zlz : Zd Zg Zev := capStep Zp (Zk 230 344 0 (Zb Zh 49 (unW 0x540001ff95fbba0f3b4af22cb595f93f0e20e95fbb95f0ea0f3b2025ae1dfa0f0e02044f0df9e1df409b9b1e023f0df9e1df0449f0e02 7))) (by decide +kernel)
def Zew : List Zi := Zl Ze 512 8 [0xe403030080a041e005,0x3030082a0436805,0x30300816043c805,0x3010543c0446006,0x3030082a0446006,0x30102c26043e006,0x80180816133e006,0x303008d60455006,0x303008380415006,0x307818380415006,0x3030082a0415006,0x27030080a0415006,0x3078400a0415006,0x3030080a3415006,0x80301c040b15006]
set_option maxHeartbeats 0 in
lemma ZlA : Zd Zg Zew := capStep Zp (Zk 230 344 0 (Zb Zh 59 (unW 0x4bd32ff3fa20001ff132dff3f32f4bd32f41f086ddf8e5df06f0df1b1d0e81df022f0b22df1b94f4bd781df022f41af2b1b1bbbbb0521ef3cbb00521ef056f2b1bbd1bde1dfaafbdbd0aaf022 10))) (by decide +kernel)
def Zex : List Zi := Zl Ze 512 8 [0x801818040b15006,0x80801c040515006,0x812018040515006,0x80c018040515006,0x31e840040515006,0x801840040515006,0x3030080a1a04805,0x1003030080a1a04805,0x310014bc0404806,0x3078141c0404806,0x30102c260404806,0x3010543c0404806,0x301064d60404806,0x303808380404806,0x30781c380404806]
set_option maxHeartbeats 0 in
lemma ZlB : Zd Zg Zex := capStep Zp (Zk 230 344 0 (Zb Zh 61 (unW 0x32f75f9cf011f0320001ff6af32f4140001ff09cf11f0832df64f32f665df409cf0981df422f45cf0732df091df022f05cf2ef0001ff240001ffdefdfcb79cb060001ff3960001ff77f3f1df9154f9954f93056df54f096df3196df 12))) (by decide +kernel)
def Zey : List Zi := Zl Ze 512 8 [0x3301808320404806,0x303808160404806,0x803808160404806,0x306008160404806,0x308008160404806,0x3038082a0404806,0x27038080a0404806,0x32b8080a0404806,0x8178080a0404806,0x31f8080a0404806,0x31205c0a0404806,0x3078900a0404806,0x180183c0a0404806,0x27018800a0404806,0x3038080a3404806]
set_option maxHeartbeats 0 in
lemma ZlC : Zd Zg Zey := capStep Zp (Zk 230 344 0 (Zb Zh 44 (unW 0xf0f22f7f1df04b4ddf68f8f0001ff422fe7f9f0df82f422fc3f1c11f8b4240001ff22f11f01ba0fa0f022f0c32df8f0df1b01d22f11f2a32df409cf11f 8))) (by decide +kernel)
def Zez : List Zi := Zl Ze 512 8 [0x30305c0a3404806,0x18800a3404806,0x8038080a0e04806,0x3080080a2e04806,0x3030080a7704806,0x8038080a1604806,0x801808161304806,0x400c041904806,0x80301c040b04806,0x80181c040b04806,0x401c040b04806,0x801830040b04806,0x801840040b04806,0x8018182e0b04806,0x801818044904806]
set_option maxHeartbeats 0 in
lemma ZlD : Zd Zg Zez := capStep Zp (Zk 230 344 0 (Zb Zh 65 (unW 0x601dfef1df501dfcf1df401dfbf1dfcc1d0cd101df510001ffa2f1b1d450001ff5c1da0f822df1b0cb7cfdf0df009cf0a2f001f0e04b05c0e20001ff722dfcf0df191df1d0bf0df61fcd07cffd2b1dfaf0df140001ff2cf8f1df70e0bc5df7708b77cf 13))) (by decide +kernel)
def ZeA : List Zi := Zl Ze 512 8 [0x801818041504806,0x801818045604806,0x803808720504806,0x801818860504806,0x8038ac040504806,0x80385c040504806,0x80388c040504806,0x81201c040504806,0x80781c040504806,0x80c01c040504806,0x440401c040504806,0x210401c040504806,0x4b0401c040504806,0x9001818040504806,0x40bc040504806]
set_option maxHeartbeats 0 in
lemma ZlE : Zd Zg ZeA := capStep Zp (Zk 230 344 0 (Zb Zh 61 (unW 0xfba11dfa2f9bf1df993201ef997e0df202df0511df9cf51fa2f9e1df411dfa2f51f18e1df6cf311df1cef1dfa0fe7f1b111dfa2fa2fcdfdfa5f15cdd1dfcb54fdf1ba2f1ba2fa2f47fcba2f1c3fa01df102df1b9cf5c801df002df94f701dfff1df94f 13))) (by decide +kernel)
def ZeB : List Zi := Zl Ze 512 8 [0x31e890040504806,0x801890040504806,0x8018fc040504806,0x8018e8040504806,0x4100040504806,0x801818940504806,0x401c2e0504806,0x8018402e0504806,0x403c0e0504806,0x183c7a0504806,0x400c1e0504806,0x400c500504806,0x3030080a040d005,0x1003030080a040d005,0x80181804050d005]
set_option maxHeartbeats 0 in
lemma ZlF : Zd Zg ZeB := capStep Zp (Zk 230 344 0 (Zb Zh 102 (unW 0xfbcb90e1b056df01f023ff8ff8f33fb196df81f1b1cfb322ffb702df100ef8fa421ef3056df54f354f196df51b0a2f1e01009cb0a2f1e011e09c421efc421ef0a2f041f0e101fb521dfa2f1ca5f2e1ed1df11c9fb121dfa2f1cf1df0e1f11df302df1b0a2f1e05c09330001ffec0001ff6ba20001ff7d0001ff6b05b0001ff6b54fdfc421ef 17))) (by decide +kernel)
def ZeC : List Zi := Zl Ze 512 8 [0x3030080a2e1d806,0x801818040b1d806,0x80181c04051d806,0x401c04051d806,0x80183004051d806,0x30102c260406806,0x3010543c0406806,0x306008160406806,0x303008920406806,0x30310c0a0406806,0xae030080a0406806,0x18030d80a0406806,0x27030ac0a0406806,0x27100180a0406806,0x27030080a3406806]
set_option maxHeartbeats 0 in
lemma ZlG : Zd Zg ZeC := capStep Zp (Zk 230 344 0 (Zb Zh 26 (unW 0x512dfc3f68fd4f665df8eddf1e0001ff41f8eddf1c16c231dfa2f1312df115c11cbf21df0e0001ff3b1dfe7f 6))) (by decide +kernel)
def ZeD : List Zi := Zl Ze 512 8 [0x3030ac0a3406806,0x3100180a3406806,0x18030080a2e06806,0x3030080a7706806,0x801818041906806,0x80301c040b06806,0x303340040506806,0x80801c040506806,0x812018040506806,0x801818940506806,0x3030080a344a806,0x3030082a042c806,0x3030d80a042c806,0x3030080a2e2c806,0x3031600a0438006]
set_option maxHeartbeats 0 in
lemma ZlH : Zd Zg ZeD := capStep Zp (Zk 230 344 0 (Zb Zh 5 (unW 0xa10001ffbc5df68f612dfc3f 2))) (by decide +kernel)
def ZeE : List Zi := Zl Ze 512 8 [0x3168080a4c02005,0x3030080aa602005,0x3032580ad102006,0x30311c0a9702006,0x3030080b0a02006,0x3038080a5e02006,0x30305c0a5e02006,0x27030080a9802006,0x3030ac0a6402006,0x3100180a6402006,0x1818323402006,0x3080080a8302006,0x303008167102006,0x183c0a7102006,0x8030080a6c02006]
set_option maxHeartbeats 0 in
lemma ZlI : Zd Zg ZeE := capStep Zp (Zk 230 344 0 (Zb Zh 47 (unW 0x431df68f0114014cfa1f1e075fc50001ff70082f047b1bc3fc3f311fc3f13c3f3d4f02b42f522df30b54f054f229052df2192df 7))) (by decide +kernel)
def ZeF : List Zi := Zl Ze 512 8 [0x3030080ad202006,0x3030080a5a02006,0x303008160e02006,0x33038080a0e02006,0x8038080a0e02006,0x3060080a0e02006,0x30385c0a0e02006,0x30781c0a0e02006,0x303008163802006,0x3030082a3802006,0x31030080a3802006,0x3030f80a3802006,0x3030080b0b02006,0x303008164f02006,0x3060080a4f02006]
set_option maxHeartbeats 0 in
lemma ZlJ : Zd Zg ZeF := capStep Zp (Zk 230 344 0 (Zb Zh 18 (unW 0x1bdefdf1bdb1df531df1b12cf1bc8f13f4c3f361d1df43 3))) (by decide +kernel)
def ZeG : List Zi := Zl Ze 512 8 [0x30102c26a302006,0x30300816a302006,0x30300826af02006,0x180826af02006,0x30102c266302006,0x80102c266302006,0x3010543c6302006,0x303008828d02006,0x1808828d02006,0x301224161302006,0x301094161302006,0x3010a4161302006,0x303808161302006,0x803808161302006,0x308008161302006]
set_option maxHeartbeats 0 in
lemma ZlK : Zd Zg ZeG := capStep Zp (Zk 230 344 0 (Zb Zh 61 (unW 0xbaf5cfb10001ff1b84ddf1d1b08e5df67ddf11f01b32f41f41f97f5cf47f0760001ffa7f057f1b041f0041f065f5cf05d0001ff665df11f4f10001ff1b84ddf1d1b8e5df11f0e041f0041fbb067fdf5cf02521ef8af591df47f8af 12))) (by decide +kernel)
def ZeH : List Zi := Zl Ze 512 8 [0x3031a8161302006,0x19a8161302006,0x303009601302006,0x1809601302006,0x303808381e02006,0x30781c381e02006,0x3038082a1e02006,0x1809a61e02006,0x30300816c502006,0x181804c702006,0x80301c041c02006,0x8078180e1c02006,0x3078900c1c02006,0x303030046002006,0x1830046002006]
set_option maxHeartbeats 0 in
lemma ZlL : Zd Zg ZeH := capStep Zp (Zk 230 344 0 (Zb Zh 71 (unW 0x3e040630001ff94f4c7f3e1df931df32f65f1e1df831df32f37f4e05b0001ff74f36f00c8f041fad0df0e041fe8f4665df67ddf11f0a40001ff32f665dfe6ddf11f07b0001ff07f32f4665df67ddf11f0fbf041ff12df0e041f9c5dfd71df5cfef0001ff9301ef1b041f041f0e0f91df5cf 15))) (by decide +kernel)
def ZeI : List Zi := Zl Ze 512 8 [0x314018186002006,0x18a0186002006,0x1830041902006,0x3101818041902006,0x1380c0c1902006,0x32001804d402006,0x181804d402006,0x30301c044102006,0x500301c044102006,0x303148044102006,0x1948044102006,0x1818050c02006,0x1818050d02006,0x18194e0b02006,0x303009aa0b02006]
set_option maxHeartbeats 0 in
lemma ZlM : Zd Zg ZeI := capStep Zp (Zk 230 344 0 (Zb Zh 48 (unW 0x2b1be12df09321ef82f6e0761dff3f004efdf0232f0ac7ac250df075f02f4b2f4b4ddff2f7bac40e07080e3f1e04cb0fb94f5e1df 7))) (by decide +kernel)
def ZeJ : List Zi := Zl Ze 512 8 [0x1809aa0b02006,0x303009120b02006,0x303008e60b02006,0x306008ca0b02006,0x303008ca0b02006,0x3038084a0b02006,0x8038084a0b02006,0x3060084a0b02006,0x303008b80b02006,0x306008520b02006,0x303008b00b02006,0x1818860b02006,0x303008fe0b02006,0x303200040b02006,0x303174040b02006]
set_option maxHeartbeats 0 in
lemma ZlN : Zd Zg ZeJ := capStep Zp (Zk 230 344 0 (Zb Zh 31 (unW 0x1621ef41f0082f241f32f41fcaf47f2cafa30001ff5cd201ef668df0caf8af47fcaf8afcaf8af081df057f0041f 6))) (by decide +kernel)
def ZeK : List Zi := Zl Ze 512 8 [0x3031d0040b02006,0x303188040b02006,0x303204040b02006,0x30311c040b02006,0x303358040b02006,0x1b58040b02006,0x30601c040b02006,0x80601c040b02006,0x30801c040b02006,0x80801c040b02006,0x303208040b02006,0x31d030040b02006,0x308030040b02006,0x303198040b02006,0x1998040b02006]
set_option maxHeartbeats 0 in
lemma ZlO : Zd Zg ZeK := capStep Zp (Zk 230 344 0 (Zb Zh 26 (unW 0x36f57fd31df312df95f5d0001ff1d11f0e041fcaf0041f9321ef94f0cafcaf94f032f2 5))) (by decide +kernel)
def ZeL : List Zi := Zl Ze 512 8 [0x3030d4040b02006,0x18d4040b02006,0x3031d4040b02006,0x19d4040b02006,0x317818040b02006,0x817818040b02006,0x312018040b02006,0x31f818040b02006,0x31d018040b02006,0x333818040b02006,0x320018040b02006,0x18187c0b02006,0x181a1c0b02006,0x18186c0b02006,0x1818940b02006]
set_option maxHeartbeats 0 in
lemma ZlP : Zd Zg ZeL := capStep Zp (Zk 230 344 0 (Zb Zh 29 (unW 0x20020029301ef0032f013f257f3b0001ff20041dfbf1df1e094f1e047f0 4))) (by decide +kernel)
def ZeM : List Zi := Zl Ze 512 8 [0x18182e0b02006,0x1818d40b02006,0x3078180e0b02006,0x8078180e0b02006,0x314018180b02006,0x18a0180b02006,0x183c0c0b02006,0x18a00c0b02006,0x1818050f02006,0x1818051002006,0x80301c044902006,0x303030044902006,0x1830044902006,0x180a221502006,0x180a241502006]
set_option maxHeartbeats 0 in
lemma ZlQ : Zd Zg ZeM := capStep Zp (Zk 230 344 0 (Zb Zh 33 (unW 0x441f056f441f1e0241dfef1df056f0056f00fe0141dfdf1dff3f0041f67fdf0e041f09301ef00 5))) (by decide +kernel)
def ZeN : List Zi := Zl Ze 512 8 [0x1818b01502006,0x80301c041502006,0x303030041502006,0x1830041502006,0x80301c045602006,0x303030045602006,0x1830045602006,0x183004a902006,0x30600a260502006,0x803808b80502006,0x306008b80502006,0x306008b00502006,0x80301c860502006,0x303030860502006,0x1830860502006]
set_option maxHeartbeats 0 in
lemma ZlR : Zd Zg ZeN := capStep Zp (Zk 230 344 0 (Zb Zh 33 (unW 0x82f20841df102df41fcaf1c5ccafc3f8af3621ef2e094f4441df002df0e094f4341dfff1df2621ef56f3c41f3b3c 6))) (by decide +kernel)
def ZeO : List Zi := Zl Ze 512 8 [0x306450040502006,0x803974040502006,0x306174040502006,0x306188040502006,0x310311c040502006,0xae0301c040502006,0x900301c040502006,0x31f81c040502006,0x81f81c040502006,0x81d01c040502006,0x310801c040502006,0x3082c4040502006,0x1c54040502006,0x36b830040502006,0x817830040502006]
set_option maxHeartbeats 0 in
lemma ZlS : Zd Zg ZeO := capStep Zp (Zk 230 344 0 (Zb Zh 25 (unW 0xebf6b36f12b611efc3f1185f37f1ebf1b1471df11f8e0df202dff3f1621efacf1621ef1b71df 5))) (by decide +kernel)
def ZeP : List Zi := Zl Ze 512 8 [0x312030040502006,0x31f830040502006,0x1c58040502006,0x1c5c040502006,0x36b818040502006,0x38c018040502006,0x3117818040502006,0x38c818040502006,0x3120018040502006,0x38d018040502006,0x38d818040502006,0x2101819b00502006,0x18307c0502006,0x1832380502006,0x80301c6c0502006]
set_option maxHeartbeats 0 in
lemma ZlT : Zd Zg ZeP := capStep Zp (Zk 230 344 0 (Zb Zh 26 (unW 0xebf91149f21132f4432f44636ddfcc146b611efc3f1e1671df0 4))) (by decide +kernel)
def ZeQ : List Zi := Zl Ze 512 8 [0x18306c0502006,0x80301c940502006,0x303030940502006,0x1830940502006,0x312019b20502006,0x18302e0502006,0x27078180e0502006,0x8078400e0502006,0x183ca40502006,0x3140e8180502006,0x314040180502006,0x183c180502006,0x18018a0180502006,0x3078906a0502006,0x30795c0c0502006]
set_option maxHeartbeats 0 in
lemma ZlU : Zd Zg ZeQ := capStep Zp (Zk 230 344 0 (Zb Zh 33 (unW 0x122df468f110140a5fb6fdf0140251df1f3f022df110049f2449f051df302df0049f2 5))) (by decide +kernel)
def ZeR : List Zi := Zl Ze 512 8 [0x8508bc0c0502006,0x3600fc0c0502006,0x3140e80c0502006,0x310183c0c0502006,0x3101c740c0502006,0x100316818040526005,0x8018b4040526005,0x3030080a8f02026,0x3030080a5a02026,0x1808320e02026,0x3030082a0e02026,0x183c0a0e02026,0x801818040b07026,0x401c040507026,0x801840040507026]
set_option maxHeartbeats 0 in
lemma ZlV : Zd Zg ZeR := capStep Zp (Zk 230 344 0 (Zb Zh 66 (unW 0x1c94bfb810001ff910001ffa2f1822df0e12cf1751df8e0001ff40f910001ff0cf0cf9a2f1e194f7cffd2b0b0cf0b8cfa2fa2f4b2b1e4bcd0cf7cffdc20001ff0cf7cffdfd927f052df01f20227af192df9222dff8f43f1b6fdf37f0ee0001ff9 13))) (by decide +kernel)
def ZeS : List Zi := Zl Ze 512 8 [0x801880040507026,0x80184004050b026,0x181c04056d012,0x30305c0a0e2f012,0x8030080a0e36012,0x183c0c0548812,0x3030080a0e69012,0x1818040547812,0x18d404058f012,0x181804052d012,0x3030080a2e07012,0x1818040b07012,0x801818040b07012,0x1818041507012,0x30385c040507012]
set_option maxHeartbeats 0 in
lemma ZlW : Zd Zg ZeS := capStep Zp (Zk 230 344 0 (Zb Zh 59 (unW 0x17f17fd81dfbdc0f56f732df061df1bb32df40f060001ff900001ffcc632df860001ff1b710001ff1bfd1b3e0001fffd8b0e11bd10001ff0e0001ff8b690df5fd120001fffd160f1c22df1d10001ff68f35e0001ffc3f0b17f0e11be7f82fa0f4bc51df9a2f722df4b 14))) (by decide +kernel)
def ZeT : List Zi := Zl Ze 512 8 [0x30388c040507012,0x30781c040507012,0x80181c040507012,0x210181c040507012,0x1981c040507012,0x401c040507012,0x1830040507012,0x801830040507012,0x18d4040507012,0x18186c0507012,0x181c2e0507012,0x181a3e0507012,0x183c0e0507012,0x183c0c0507012,0x312018040517012]
set_option maxHeartbeats 0 in
lemma ZlX : Zd Zg ZeT := capStep Zp (Zk 230 344 0 (Zb Zh 68 (unW 0x7af57f98b11fd1fd11f00001ff17ff0f1baf0e1599fd3e0001ff17f0e15999b8b0e1461df16f0001ff15e0001ff0e16ce10001ffa00001ff17f17f0001ff112cf11700001ff17f0e132ff0f232df261dfcb117f17fdefdff0fd22df17f9cf 12))) (by decide +kernel)
def ZeU : List Zi := Zl Ze 512 8 [0x308018040b0b012,0x80801c04050b012,0x31d03004050b012,0x30803004050b012,0x31f81804050b012,0x3078400e050b012]
set_option maxHeartbeats 0 in
lemma ZlY : Zd Zg ZeU := capStep Zp (Zk 230 344 0 (Zb Zh 20 (unW 0x1e7f81fe7fe7f1e7f440001ff6c0001ff157fe7f661df1be5df4ba1f4cfe7fa0f 5))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZtG : List Zi := (((((Zhw ++ (Zhx ++ Zhy)) ++ (Zhz ++ (ZhA ++ ZhB))) ++ ((ZhC ++ (ZhD ++ ZhE)) ++ ((ZhF ++ Zec) ++ (Zed ++ Zee)))) ++ (((Zef ++ (Zeg ++ Zeh)) ++ ((Zei ++ Zej) ++ (Zek ++ Zel))) ++ ((Zem ++ (Zen ++ Zeo)) ++ ((Zep ++ Zer) ++ (Zes ++ Zet))))) ++ ((((Zeu ++ (Zev ++ Zew)) ++ (Zex ++ (Zey ++ Zez))) ++ ((ZeA ++ (ZeB ++ ZeC)) ++ ((ZeD ++ ZeE) ++ (ZeF ++ ZeG)))) ++ (((ZeH ++ (ZeI ++ ZeJ)) ++ ((ZeK ++ ZeL) ++ (ZeM ++ ZeN))) ++ ((ZeO ++ (ZeP ++ ZeQ)) ++ ((ZeR ++ ZeS) ++ (ZeT ++ ZeU))))))
set_option maxRecDepth 16384 in
lemma Zq : Zd Zg ZtG := (Za (Za (Za (Za (Za ZnP (Za ZnQ ZnR)) (Za ZnS (Za ZnT ZnU))) (Za (Za ZnV (Za ZnW ZnX)) (Za (Za ZnY Zlh) (Za Zli Zlj)))) (Za (Za (Za Zlk (Za Zll Zlm)) (Za (Za Zln Zlo) (Za Zlp Zlq))) (Za (Za Zlr (Za Zls Zlt)) (Za (Za Zlu Zlv) (Za Zlw Zlx))))) (Za (Za (Za (Za Zly (Za Zlz ZlA)) (Za ZlB (Za ZlC ZlD))) (Za (Za ZlE (Za ZlF ZlG)) (Za (Za ZlH ZlI) (Za ZlJ ZlK)))) (Za (Za (Za ZlL (Za ZlM ZlN)) (Za (Za ZlO ZlP) (Za ZlQ ZlR))) (Za (Za ZlS (Za ZlT ZlU)) (Za (Za ZlV ZlW) (Za ZlX ZlY))))))
def ZhG : List Zi := Zl Ze 512 9 [0x3030080a040096d,0x1003030080a040096d,0x606010140801051ed,0x60601014080105229,0x60601014080105481,0x6060101408010a029,0x60601014080108829,0x6060101408011b829,0x60601014080109029,0x60601014080119029,0x60601014083c00829,0x60601014085100829,0x60601014080900829,0x20060601014080900829,0x3030080a0900829]
set_option maxHeartbeats 0 in
lemma ZnZ : Zd Zg ZhG := capStep Zq (Zk 230 801 0 (Zb Zh 393 (unW 0x6bcdcb74f923f9fb6b9a1f00f96b00f9a1f00f93a3fd4fdb3a1f00f323f903f6b997f3f0dfa1f00f6a1dfb60001ff3302f6b9d7f1f0df00fa1f00fea2df1c72fe9f1b1c001df3ad309a1df1f2dffba7f100e00f3ad6b3141eff01df3a1f33b3a91df0338c36c801df33f0001ff3d9f3501df00f90f2df38a0001ff0b100db3db3d2fdf2341ef1341efdb303038c3db3031e051bbbbbcf0dfdbbb326b2028c2233b22cc0b0b22592df52bbb0e274f221b2cbbbb28f0dfdbbb3b223b26b2991df0228c2232e25227f0df2cbbbb29dbbbe4f9241ef0341ef2bc6b2891df0228c2230e25bcd62df221bbbb9dbbb91ff241efe241ef23b2028c2232250b0e2fbcb0ebb3f0dfdbbb2220fd241ef0e23b26b28c2230e2552942df0e2110f10f0e3bcf8241ef86f3b36b3791df0338c3225532df321009db00e23b0210f8c2e21b1e01f0dfdb01e256c3b2691df6b2210f8c2e21b006cdb0bc0e20f0df223ba7f6b220210f8c222a1df0e21b21b1b252c2cb20e02fbdb056e23b0b1e5071f2b02b0b5521b20b552e0f008fe5 49))) (by decide +kernel)
def ZhH : List Zi := Zl Ze 512 9 [0x1003030080a0900829,0x60601014080d00829,0x20060601014080d00829,0x100601014080d00829,0x60601014980400829,0x606010142c0400829,0x303008160400829,0x100303008160400829,0x606010940a0400829,0x200606010940a0400829,0x606010a40a0400829,0x200606010a40a0400829,0x606010e40a0400829,0x6063e8080a0400829,0x606158080a0400829]
set_option maxHeartbeats 0 in
lemma Zoa : Zd Zg ZhH := capStep Zq (Zk 230 801 0 (Zb Zh 327 (unW 0xcb02ccb2c06d0001ff0e08c0f2f2c10001ff032db020fd241ef2002205b3f316f0ac0001ff0e08c0c01df2dbdb32db002202cc0df00592df03f0016f03c0001ff008c0130001ff2db2dbdb30202020e05a5feaf560001ffc1feafd041ef2141ef6b660001ff16f16f8c16f2c9db2316f2cf0f26cf0f16f51b1ca4f203f2c7afdbfbcc1a4f3341ef1141ef3b860001ffdafdaf8cdaff4f9db2dbdb3daf96f03f261f34f2daf521b21b7b0001ff202c002b40001ffdb04e23bfbcb02c1b0cb070f3c01b02f002fbb7f27db30001ff2db0270f03b2fb20200e2fb3b1c120001ff20210f03a1df2492df221c002fb1c2260f208c0f6f801dfdb0bc7f0001ff22bcf8241ef86f2e255202f0032321df208c029000e2113df54f0e2cb212cd2003dd332c34e2cb61f1078f78f1e36b3038c3274fe2f36c78f031df392df6bfbcb91bcb74f02fcb2c0a1ffb860001ff0e00f37ddb00f46f1cff11df7a1df3d11df00f3c0001fffa2df621df292df 46))) (by decide +kernel)
def ZhI : List Zi := Zl Ze 512 9 [0x606118080a0400829,0x6038080a0400829,0x606038080a0400829,0x200606038080a0400829,0x1006038080a0400829,0x606060080a0400829,0x200606060080a0400829,0x3060080a0400829,0x1003060080a0400829,0x62d030080a0400829,0x20062d030080a0400829,0x610030080a0400829,0x200610030080a0400829,0x653030080a0400829,0x620030080a0400829]
set_option maxHeartbeats 0 in
lemma Zob : Zd Zg ZhI := capStep Zq (Zk 230 801 0 (Zb Zh 394 (unW 0xfb7d0001ff06b0a4f3341ef1141ef08ca3f0e0d1f27d0307f6b00db001b025f0df020e052fb1c1120f4f08cdcdc00ad6b3141efdb05e2cbe2f81f5b0001ff64f7d510001ff91f3bfba3f6bfb46f6b01b0001ff96ffaf8cfaffaf27d6b367f6b601dfdbfaf91ff241efe241ef02adf07f6b26bfaf55dfc27d3b0001fff6f00fd11df76f9d3df3fcfc6b3bfbb7f6b01b07b0001ff76f8c76f076f200f6b3251f6b710001ffdb76f6b26b222b2b76f54f0b3af202c020af20e02b20001ffdb04e23bfba3f02cb30001ff59f046f05d3c05d5d002fb51f227f300001ff2db025d03b26c20200e21c3b76fb50001ff025d025a1df2892df0e20affc03afb20001ff00f3bfbd7f13bfcfc12c0130001ff1c29f08b0001ff5d05d8c5d1227f9200001ff200f93db5da7f2f2f21081df26b5d9792df6b6c23f155f72f430001ffed0001ff2c53f6c0af0efc1cf2f110001ff3dbfc9f0001ff9f0df1c13fa50001fffc4a1df692dfda0001ff0d00af120001ff0d0141ef6b97f7d030001ffcc29f01af53ffcfc8cfcfc103f9110001ff23dbfcaf0001ff7f0dfc60001ff51f2113f36ffc0b6b430001ff13af0e0001ff16bfc153ffc153ffc1fb02f710001ff0e1e3fdb153ffc17d6b181f13f0001ffb30001ff53ffc440001ff1e2f6b17d0f0001fff30001fffc53ffc77f72f500001ff1b21b29d0001ff0e08c009a0001ffd2fdf2341ef1341ef05e25 65))) (by decide +kernel)
def ZhJ : List Zi := Zl Ze 512 9 [0xe403030080a0400829,0x3003030080a0400829,0x8803030080a0400829,0x4203030080a0400829,0x9603030080a0400829,0x8403030080a0400829,0x13203030080a0400829,0x1072030080a0400829,0x3168080a0400829,0x1003168080a0400829,0x1003030080a4c00829,0x60601014085100919,0x3030080a0400919,0xa003030080a0400919,0x3030082a04008b1]
set_option maxHeartbeats 0 in
lemma Zoc : Zd Zg ZhJ := capStep Zq (Zk 230 801 0 (Zb Zh 410 (unW 0x41b4ebd1f4400bf3c40e1b62f4b141efeb01b41b4eb0cb03c1b41b4eb08141ef1b048f3c06d1df404eb00a92df65f071b01b1c0a2141ef01b2e03356c30057fbcc0a7a0f7f3c7f7fac0a03730303543f78b5a5f7f53303f700af7f0e03550700db918dfed4341ef1341ef0373035370db051b291b02cff0001ff20e010f0e2421dfdb0221b9d3df0e25d27dd9f202c207f20e02d11dfdb00e276f02ad3df0e23bfbd7f0c0f0f6f076f3c076f76f00227f251f501df2db0276f03b26b20200e23b0276f2b76f02113df20b2210f2392f2177f22c12f20e033db32bc28041ef8041ef0e26b208ce9f20e06bdb03e20d0141ef6b009f8c0e3c2920001ff3b36bdb3c3b2323b3b0b21b234f07f2c08c09f21e0238fdb02bf0df6e201b0a3f07feafd041ef2141ef08c67f2e0251f03038fdb00af0df020321e0521b227f27f267f208c09f20e0a10001ffdb0bc2e25523b72fa3f06c0001ff8c0e69f23d10001ffdb69fe4f9241ef0341ef69f323b3b553b32af13c51df030e3c0e3db33bcbc223b8041ef8041ef3b992df 50))) (by decide +kernel)
def ZhK : List Zi := Zl Ze 512 9 [0x30300816040086d,0x10030300816040086d,0x3030083204009b9,0x6060101408010a07d,0x6060101408010907d,0x6060101408090087d,0xc0c0202858080d0087d,0x60601014080d0087d,0x6060101556040087d,0x6060101470040087d,0x606118080a040087d,0x606038080a040087d,0x24203030080a040087d,0x1003030080a040087d,0x4203030080a040087d]
set_option maxHeartbeats 0 in
lemma Zod : Zd Zg ZhK := capStep Zq (Zk 230 801 0 (Zb Zh 386 (unW 0x60f08b0c2dd041efb341ef0d3f61f000c05230ce0f56586f550c521b21b1c252c260f20e01b1c3e9fdb05686f652230f0b80f550cd3f2bb4f2b632e0f36586f554d0141efa341ef0c8b1b7d052bd3f2bc1f48f23e0f0b50b5686f0b0b50b27d28b0020512f8b4021ef9341ef3056586f60e580f0cb4f2b30f0b55d3f2b2e0f2355686f0e5061b61b0b6656cc062cd20b55203660b1241ef80f0c1bf1b1b3a58df1be0f30f303d3f335313f7d2fb02bf60001ffa48df8341ef38be0fcd3502df033d3f30b3535320b213df30bbbe0fe4f7341ef0341efbc86f30f61c566d3f6236526f86f386f386f386f36341ef5341ef86f6c330f384f533d3f361241ef1241ef588eb478f141ef801b2b81d0df82b84e141ef701b81b8eb47060f00b2b8842b70e141ef2b02b2b00e847000b0b001b01bcc002c70f3c0cb60f0b141ef0d4fdb70f0e0bb9141ef1e0bb3c1b01b0cb070f3c0cb0e1b0b141ef00cb0c8f0e070f03cbbfbbb0bb09141efbb0bb3c0cb6e1df2e0b92dfbb0 47))) (by decide +kernel)
def ZhL : List Zi := Zl Ze 512 9 [0x3030080aab0087d,0x606010140801090c1,0x606010145c04008c1,0x3030080a04008c1,0x60601014080900899,0x3030080a0400899,0x606010141c0404899,0x3030080a0e02099,0x3030080a0400c89,0x801818040500b6e,0x801818040500b72,0x60601014700400852,0x303008320400852,0x303008160400852,0x3030082a0400852]
set_option maxHeartbeats 0 in
lemma Zoe : Zd Zg ZhL := capStep Zq (Zk 230 801 0 (Zb Zh 340 (unW 0x20001ffd1fcdd22df52bdfec07b3b7b47b446d6d07bbbbb22ec223b204f2583df022022b6d6de20dfb22df4b6dd19df7bec4b7bf9f4b84b446d704b69c3ecfbfbc23df321dd2c10dfc10df233db321dd2810df810df233db370b5a7a02b72b0b5a03737241ef530355755f341efa0e5355755a0e53330f6c0b1e52b2b30f2b0bae5cc330f3532b35537e53fb0b2b0b0b8b0b6cd0fe341efd341ef4c36c37d8b332b30e0b30f6c0b1e52b2b30f2b0b55cc330f3532b3ae537e533fb0b2b6cd0fe341efd341ef4c6c392f8b332b30b0b8b0b353530e0bc0f1b01b0cc0c5f0c5fc5f0021b2cbe3f2db02c5f0cb6c1f60e3f606261c2cc20202626021b21b20201cd4fdb022686f6bb9dbbb9c9241ef0341ef6bc12f6c12df0660626bc20b0b1e502b02b0b555e6e0fe0f7e686f65e5c341ef6 39))) (by decide +kernel)
def ZhM : List Zi := Zl Ze 512 9 [0x4203030a40a0400852,0x606238080a0400852,0x610038080a0400852,0x8403038080a0400852,0x3060080a0400852,0x31a8080a0400852,0x62f030080a0400852,0x640030080a0400852,0x3078180a0400852,0x801818040b00852,0x1003030084a0500852,0x100303008520500852,0x100303008720500852,0x1003030f8040500852,0x1003030ac040500852]
set_option maxHeartbeats 0 in
lemma Zof : Zd Zg ZhM := capStep Zq (Zk 230 801 0 (Zb Zh 126 (unW 0xdd497dfd5fdddd4021efedddccfdbba7dfdcccfdddb1a4fdd63fdb213fdd10fbb1e2db26d6d1332df179f6dec17b7d3df1446d6d71012d6d132df2ec6c0c3df346d032df2ecfbdb3df346d1f22df79fec17b3b141446d700e1214c79fec123b0e12c3df0110152fdfec83b4d4e22df954dfc0f64dd5ccfece9f534ba7dfd5fec46e11ef2d1c3df 17))) (by decide +kernel)
def ZhN : List Zi := Zl Ze 512 9 [0x303150040500852,0x10030301c040500852,0x80301c040500852,0x100303030040500852,0x801830040500852,0x100359018040500852,0x100308018040500852,0x31e818040500852,0x100310018040500852,0x103101818040500852,0x101801818040500852,0x420801818040500852,0x840801818040500852,0x8018187c0500852,0x606010142c3802052]
set_option maxHeartbeats 0 in
lemma Zog : Zd Zg ZhN := capStep Zq (Zk 230 801 0 (Zb Zh 92 (unW 0x9cbcfbcfecbc21dd79f28c8c50e352fdf3cbba7df61f235223c0fa4f12f2331ad79fdc150e1db1cb61f91f211314cdd6c79f2bbbb1e2db2d0f1181f230e1dd6c1112f1e1db152fdf332df133bb79fccfccf50e9ba9b 11))) (by decide +kernel)
def ZhO : List Zi := Zl Ze 512 9 [0x303008160400c8e,0x3030082a0400a2e,0x606038080a0434046,0x60601014080d1b846,0x60601014080909046,0x60601014080d09046,0x606038080a0409046,0x3100180a0409046,0x60601014082a00846,0x60701014080900846,0x6060b814080900846,0x310014080900846,0x1003030080a0900846,0x4e0601014080d00846,0x60615814080d00846]
set_option maxHeartbeats 0 in
lemma Zoh : Zd Zg ZhO := capStep Zq (Zk 230 801 0 (Zb Zh 155 (unW 0xeafdf20fcd960001ff67f20f33f103df63f0dffbd32df20f2e2df6b33fdb6c72bcc4c2b932df772b00bcd33fdcf51f07e9f7d0f20f8b42021eff20001ff713df3b1fc32dfad0d220f8bfb13f33ff20001ff2f0001ff420f56c4b33f110001ff513df31b7b2b2bd40001ff1e7b0c2f1b7b33fbc47b44d7b6d5fc2f06f4d5fd50001ff5c2f497dfd9f50f48fd0f7bd5fcd060001ffc2f497df97f4f4f89f958df0b91f4b4d7b89fe42df48141ef310001ffd1f832df3c02adf7b017df07b03b7b47b447b7b07b9141efbbbb3c2297df0223b204f2683df01e2 27))) (by decide +kernel)
def ZhP : List Zi := Zl Ze 512 9 [0x62003014080d00846,0x60601014680d00846,0x1003030080a0d00846,0x60601014089500846,0x60601015300400846,0x60601014c80400846,0x1818320400846,0x303008160400846,0x1006038080a0400846,0x606060080a0400846,0x3060080a0400846,0x6603030080a0400846,0x60f0301c0a0400846,0x1003100180a0400846,0x606010149e0406846]
set_option maxHeartbeats 0 in
lemma Zoi : Zd Zg ZhP := capStep Zq (Zk 230 801 0 (Zb Zh 143 (unW 0x35f0df1bcb1b1c6c7b04df32df7b43f43d3df72021ef20d620f3b633f242dfbbbb2220f00e23b24b3df133f033f221342df42620f6b1ab3df633f4f0dfc32df20fda3df6b33fdbbb1bbbbb2220f00e23b204f233f033f0e22b772b2b72b7cb1c71b72b2b0ba32df7b0e70b2b7b0b0b7b77f1e733f771c7720f533f20f5b3f33f2bf620f533ff0f2bf320f3b3b33fdb20f103df33f6e32df5cd960001ffa13df 20))) (by decide +kernel)
def ZeV : List Zi := Zl Ze 512 9 [0x606010142c0406846,0x3030080a3802046,0x3030080a2e02046,0x60601014080900a3a,0x6060b814080900a3a,0x60601014080d00b3a,0x606010140809009da,0x60601014080d009da,0x606038080a04009da,0x3030080a16021da,0x610038080a04009a2,0x3078180a04009a2,0x3120180405021a2,0x3060080a0400c92,0x31a8080a0400c96]
set_option maxHeartbeats 0 in
lemma ZlZ : Zd Zg ZeV := capStep Zq (Zk 230 801 0 (Zb Zh 153 (unW 0x4191f0e43b10e4702e1e6f1223b13c3df01100e1e6fe6f778dfe6f0c9be6f1e911efe6f21f21f0e142f17b117b7b00e17be6f4005c42df8b401eecbc4b0e6ec3ec4d46d5f66f8bb3df64d5fec5df2df3d2f53b1fd0f4d5fec58377320f1b99f3d2f2bf3b1fd0f20f400001ff4f20001ff713df3b1fd0f420f8b83773440001ff20e051b401b542dfcb11ef033f6cb11ef80f0c0bb4f730df58b4730df26533f52bc 21))) (by decide +kernel)
def ZeW : List Zi := Zl Ze 512 9 [0x61001014080d008de,0x3030081604008de,0x3030082a04008de,0x3060080a04008de,0x31a8080a04008de,0x30305c0a04008de,0x3078180a04008de,0x606038080a040088a,0x60f0301c0a040088a,0x30301c04050208a,0x3078180e050208a,0x60601014080d0097e,0x3030080a040697e,0x80181804050217e,0x6100101408090084a]
set_option maxHeartbeats 0 in
lemma Zma : Zd Zg ZeW := capStep Zq (Zk 230 801 0 (Zb Zh 199 (unW 0x774df49c2df66f0df281b26b6b472c21b20e0d1f93f26bdb026280f0c7b0dfd1fc1f284b4704b878dfa58df0b656878dfa58df0b30c4d1e412f41e0df1e0df01e0dfc0fcb013f6c4cc7b4d440c3e41e0df01e0df1e0dfcccb212f6c481f644d48f20f4c52df7b43f43d3df14d448b620f78761e411491f748b14401e191f7448b14401134191f4473b11e4dcf44702e1e6f1523b151510100e1cc1dfd1ff42df91f0e43b7bd1f4d1f407b07bbbbb91f04f223b20200e2f4fea11ef91f6 24))) (by decide +kernel)
def ZeX : List Zi := Zl Ze 512 9 [0x6200101408090084a,0x60601014083b0084a,0x6060101408920084a,0x300601014080d0084a,0x6060101408590084a,0x6060101408700084a,0x30300832040084a,0x30300816040084a,0x3030082a040084a,0x1006038080a040084a,0x610038080a040084a,0x3060080a040084a,0x31a8080a040084a,0xa003030080a040084a,0x30305c0a040084a]
set_option maxHeartbeats 0 in
lemma Zmb : Zd Zg ZeX := capStep Zq (Zk 230 801 0 (Zb Zh 170 (unW 0x99c97b7bbc71447b7b07b03ea1df9762dfbce4f07b99c3b7b7bbc41447b707b019bb9c3b292bc915c3df02202214d0b647f0df99ce911ef6b6b4c3df1dc1dfd1f662df9c3b7b7bbc47b447b7b07b07bbbbb9c3b22bcbc04f2783df02200e22b7b7b2b3af7b9c0b7ba32df7b7bbc87b447b707b04b9cbc405369cec5fbe8f36f3e4f9c23f03f5ed7b9cbc40037b9cec546cf023df30af4c4c9c932df840 20))) (by decide +kernel)
def ZeY : List Zi := Zl Ze 512 9 [0x3078180a040084a,0x3003030080a042c84a,0x3030080a0e0204a,0x3030080a4f0204a,0x3003030080a2e0204a,0x303008b0050204a,0x30318804050204a,0x3003030d804050204a,0x30030308c04050204a,0x31201804050204a,0x270181804050204a,0x18018186c050204a,0xa003030080a0400a52,0x606010140809008ca,0x1003030080a09008ca]
set_option maxHeartbeats 0 in
lemma Zmc : Zd Zg ZeY := capStep Zq (Zk 230 801 0 (Zb Zh 171 (unW 0x8f0df700001ffec6b7f0001ff3d0f7bec272df849023df3fa1df1bcb50778df9c9bc2f9cb65df9c9bce4f9c89f6d5f4231efc2f5c2f5c62dfc2f0ee40dfbce4fc2f669c6778df778df0c596fb4f2be911efbc9121f21f5b2b004dfa62dfc2f9ced9bc2f9c9bc2f9cd5f80f9c6c2f2d5bc2f5b4f2be4fbc21f9ba9bccf80f2d3bc2f0bc2f6c2fb4f770df5dce4f5bc0e9b9241efbce4f9c9cbcf80f0cb4f2b9c6e4f5e4fbc4b5b52b3592b55bc4b172f5952b2b05f3ece4fe4f9c7b7b999c5b7b7bbc447b7b7107b01 26))) (by decide +kernel)
def ZeZ : List Zi := Zl Ze 512 9 [0x60601014080d008ca,0x1003030080a0d008ca,0x3030081604008ca,0x606038080a04008ca,0x1006038080a04008ca,0x606060080a04008ca,0x3060080a04008ca,0x3030080a16020ca,0x18018180405020ca,0x44018180405020ca,0x60601014080900876,0x60601014080d00876,0x606038080a0400876,0x3030080a0404876,0x3030080a0406876]
set_option maxHeartbeats 0 in
lemma Zmd : Zd Zg ZeZ := capStep Zq (Zk 230 801 0 (Zb Zh 187 (unW 0x80f0c50fb4f9b0df9b0df3b2461f4509b0dffb50f23fe2f66cb1f44ba0dfba0df1cd0f444c3b6c1e40ba0df44a72df02fcd3dfa0f64d49c45620f787649c20f5699f5bbb0001ff53b1fd0f4420f5684920001ff123df329c1c29b9c29c0ec9c0eecbc22ec9c9b9c9c180df29c9c69c66029b1eecbc4b0e6ec3ec61fbb3b572df223b2f60001ff18c3df02202217b772df6b16b67c3df9f0df072df9c6b6c3df14d7b9c672df185b0001ff64bbbb3b2023b204f2df0001ff02200e2ec3b3b03df39cec372df350f5bc23df3 26))) (by decide +kernel)
def Zfa : List Zi := Zl Ze 512 9 [0x3030080a7702076,0x3030080a1602076,0x30301c040502076,0x2701818040502076,0x1801818040502076,0x801818040502076,0x801818040502122,0x3030080a041e005,0x1003030080a041e005,0x303008320455006,0x3030082a0452806,0x3038080a046e806,0x303008820428806,0x303008160428806,0x3290080a0428806]
set_option maxHeartbeats 0 in
lemma Zme : Zd Zg Zfa := capStep Zq (Zk 230 801 0 (Zb Zh 316 (unW 0x11dbdbed710717070700db918dfed02db040f040f00e0f0200db918dfed00db0bd0bd0e0bd0cecf171dbdb1dbdbf4f4c0d3b7780df171c31ef796f5e3df70bfc1df0d1f40fdcdc0dc0117df0e0ab0df4d92df40e07bae1df0e081fdcdc0dc04b4b117df04b04b8aa0df4b4b444b72b004b21b21bcb252c2cb20ebb2fbdbbb252523b220b0b1e5bb71f2b0b2b0b552392df20b552e0fbb05fe5bf0df241b21b1b41b29b2c021b21e03b2c82dfdb02622af0df241b2cbcb41b252c027d21e03b261fdb0262248b9c459c8b53c9c3c5574f9c9c69c664cb81f455b2f01ef40df2cbb8fc2f1e64d440c3e4b4f8d0df08d0df8d0df72f1b2e3f12f47d640055af0001ff48b4550ecbc4b0e63600001ff20e02cb41c45201ca72dfdb0bcfd0e6497df66 37))) (by decide +kernel)
def Zfb : List Zi := Zl Ze 512 9 [0x3060080a0428806,0x801818040554006,0x606158080a0415006,0x610038080a0415006,0x624030080a0415006,0x60f030080a0415006,0x3003030080a0415006,0x4203030080a0415006,0x3080080a0415006,0x3078180a0415006,0x80301c040515006,0x31e818040515006,0x801818040515006,0x31a8080a0493006,0x60601014bc0404806]
set_option maxHeartbeats 0 in
lemma Zmf : Zd Zg Zfb := capStep Zq (Zk 230 801 0 (Zb Zh 162 (unW 0x910001ff83d0f7713df20f38b1b1f441911adf444c3b10e47014be3df18b191ddcd5b93db36c1b0e3ad1addc11db160f2e1dd6c0e1db1fb81f110c4d5b73adf129f15b1101d20001ff5a2df8e3df18b10c060dfe2f4b4b96f4b91f4b4b612d3af4d40001ff5e2fb2f9c50c4d10c129f47720001ff8b4d4baa2df9c3df561fcdca2df40b0c43420f567f0918df014dd79f0e03dd33db35311dbdbed0100e10101 20))) (by decide +kernel)
def Zfc : List Zi := Zl Ze 512 9 [0x60601014680404806,0x607010141c0404806,0x606010145c0404806,0x607010142c0404806,0x1808320404806,0x303008160404806,0x100303008160404806,0x3030082a0404806,0x607158080a0404806,0x6070b8080a0404806,0x6062a0080a0404806,0x607118080a0404806,0x624038080a0404806,0x60f038080a0404806,0x3003038080a0404806]
set_option maxHeartbeats 0 in
lemma Zmg : Zd Zg Zfc := capStep Zq (Zk 230 801 0 (Zb Zh 191 (unW 0x560001ff9a0001ffad0e3b9c0b0c0c1d8fdd2df4c04c0d101352df3f3df660001ff43f4e2df0d0b6b3dfe6f0b0c44bd2df2ed0d22f3df87050c40c4ad2dfad4c4c0d0a4f1f3df40c49d2dfad4c0d014331ef20f0b0d1df7dd1fd1f485f2b0001ffd0f444c62f3bc0f1e40d92df427fed3dfbd7b001df1b9b2df40fad40f0fe3df7d1dfc0f02b2df00fd0f04f24c00f3b40f983df040f40f040fbb2dfe0fee3df40f223df2be1dfb1f470760001ff4784f04b4c4cb1f472b04b59f4bb1f4770aa0df4b0b07f4b32df702b04bdd3df0b4b0f1df02bc2df20d20bec0bc02df82005fd12df960001ff0b520001ffad6cfb623df0b108705 31))) (by decide +kernel)
def Zfd : List Zi := Zl Ze 512 9 [0x1003038080a0404806,0x4203038080a0404806,0x33038080a0404806,0x8038080a0404806,0x3410080a0404806,0x3060080a0404806,0x1003060080a0404806,0x31a8080a0404806,0x4e03030080a0404806,0x3178080a0404806,0x3120080a0404806,0x6603080080a0404806,0x1003080080a0404806,0x3338080a0404806,0x31e8080a0404806]
set_option maxHeartbeats 0 in
lemma Zmh : Zd Zg Zfd := capStep Zq (Zk 230 801 0 (Zb Zh 227 (unW 0xe5fe5f84dcdc1ad12adad11f4f122ad10c41adad1adad14c0e1f4f10b1601df1bccbb2df4bad4b4e3df996b4b842b4a0001ff24c0b85f96f2b94331ef2b0b0b0cb1f94b4f94a0001ff9cbad924c0e996f90b0bbc9113f260001ffc7fd0f3b34a2dfb2f4c2f58b1f441911adf444c3b11e4a4f447014af3df18b1401df10ab2df1ad1009f8b1f1419ad114c3b1250001ff011010b8f3df1523df18419a48df114c3b5511510b5156c301df0c185f0e102f144f2e1bc2df17f3df1423df0c111d9114c10e0d110d16f3df1baf0d2d4c50001ff4cbafad10d0972df5f3df201df08b2df1ad0d24f3df 29))) (by decide +kernel)
def Zfe : List Zi := Zl Ze 512 9 [0x3200080a0404806,0x6603100080a0404806,0x3030d80a0404806,0x30385c0a0404806,0x30030305c0a0404806,0x30805c0a0404806,0x30781c0a0404806,0x3078180a0404806,0x183c0a0404806,0x3030080a3404806,0x1003030080a0e04806,0x3030080a2e04806,0x1003030080a1604806,0x801818040b04806,0x100303008720504806]
set_option maxHeartbeats 0 in
lemma Zmi : Zd Zg Zfe := capStep Zq (Zk 230 801 0 (Zb Zh 254 (unW 0xb01df7d2dfed2c0dbfba01df8d1df04f0e1bcb4c2c000f4a0001ffebf40f1bdb00fe0f2d2df0e3df2801df1f1dfbc2dfe0f99ad3ec4e3df1bd02df9093d0f824c5b9db99c2df542df96701dfe12df8c2df96b32e3dfcb11ef6c560001ff77840df758fd0f874c060001ffd8fa840df497df78b840df8b649094b1f03af014c410191b1f4b1f10ea0df13c2df94b1fb1f0ea0df01fd3df1b2df1411e4194cd0f74911e401441ff3df18b10ca40001ff01fb914cde2df0e10d90e10d3df1e1210001ff2c2df1ef3df158f94f50df1b44c4b4b91f0e4b1d0f8b39c8b0cb1f141ae2df91ad114cd9fdf91ac3df0e11c2dfcf3df1623df9499d0f444c95b1e40944bf3df956994f40001ff04c4c0d2d94b1f9498e2df90ad924c0e9790b9 36))) (by decide +kernel)
def Zff : List Zi := Zl Ze 512 9 [0x1003030ac040504806,0x10030305c040504806,0x303150040504806,0x10030308c040504806,0x80301c040504806,0x31e81c040504806,0x80181c040504806,0x401c040504806,0x801830040504806,0x31e818040504806,0x101801818040504806,0x880801818040504806,0x420801818040504806,0x960801818040504806,0x801840040504806]
set_option maxHeartbeats 0 in
lemma Zmj : Zd Zg Zff := capStep Zq (Zk 230 801 0 (Zb Zh 236 (unW 0xfbf11df1c03f96b4c2c006f260df260df240001ff4bbe2dfce11ef260df91f2e3df2b11df94cf0fed0ac0001ff4cc82dfa11df4c9f0fba7df0ad0001ff3b72dfd40001ff911df992fcc4d2dfe0fec811df93b0001ff3ba2df61fdfe5fe5f3ad1adad314c0addcad0e1db16bad11fb711df1d914c2c75f90e9f0e919db97e2df9212f511df4ce2fb60001fff2fc1f144f660001ff1d44f1d144f1d1102f12fdb144f1d1fe0001ff410001ff1c19d2dfc32df44f1d1e3df8c2df1fb411df4ce3f92af9066f44f0e9199db913f943f9e5fe5f1d910c4c7d10addcad0e1ad1db14e2dfad1fb211dfd0f6b814c6b112cec2df6b0e131db16b0e1f01df4cbd2df4c79aded04c93d0f8774c95b9a978b9be01dfad2df4c904c2c04021efd01df9d2df2c04c320f 37))) (by decide +kernel)
def Zfg : List Zi := Zl Ze 512 9 [0x801880040504806,0x8018182e0504806,0x3038080a041d806,0x80181804051d806,0x801818040549006,0x60601015a20406806,0x606010152e0406806,0x60601014c80406806,0x60601014680406806,0x606010145c0406806,0x303008320406806,0x303008160406806,0x100303008160406806,0x803008160406806,0x3030082a0406806]
set_option maxHeartbeats 0 in
lemma Zmk : Zd Zg Zfg := capStep Zq (Zk 230 801 0 (Zb Zh 192 (unW 0x1d1df80f0cd1f06d0001ff3b052bdf43a2df450f0ab0df71fbd7bfb2080f20c040fdd040f2c071f2b21dfaf2df9d1df80f0c0b40001ff3b23c04f40f040f040f71fe0fd23df2ce1df80f2d50f0c50fc79df8b0df603df0e4bd19df84b444b704b09f0b4bf02df30e299fd2f0ddedd2f00399f1bfdfd2f313df2bf3cb080142c0e01e3db33fb821df80e1b14c2c79f6c660df660df1e3db35330c111b5f2df114c79f0d3b0e171ec10ba9f10bfb221df7951f914c90860001ff990e3be2df33021df04c0d7f904c04c02c00dc2df00dcf4b0db0e0d32df3e3df 28))) (by decide +kernel)
def Zfh : List Zi := Zl Ze 512 9 [0x606011700a0406806,0x1006010a40a0406806,0x606011600a0406806,0x606010e40a0406806,0x6062e8080a0406806,0x606310080a0406806,0x6062a0080a0406806,0x610038080a0406806,0x3060080a0406806,0x1003060080a0406806,0x8060080a0406806,0x31a8080a0406806,0x624030080a0406806,0x4e03030080a0406806,0x8803030080a0406806]
set_option maxHeartbeats 0 in
lemma Zml : Zd Zg Zfh := capStep Zq (Zk 230 801 0 (Zb Zh 97 (unW 0x7e0df11b66f9c3b3b50fc2fa03df535f3adf0c113b14147018b1fb20c1211dd112c12d21dfc40001ff10c113b114c11010106f11b84b0b32ddd53b2fccfa241ef4352d3ed5b0032d99fdcdd803dfb2fb2f3dceaf22cf3adf63f435 12))) (by decide +kernel)
def Zfi : List Zi := Zl Ze 512 9 [0x27030080a0406806,0x1018030080a0406806,0x4218030080a0406806,0x3030d80a0406806,0x3078180a0406806,0x3030080a3406806,0x1003030080a4f06806,0x3030080a2e06806,0x606118080a1606806,0x1003030080a1606806,0x8030080a1606806,0x801818040b06806,0x100303008720506806,0x1003030ac040506806,0x303150040506806]
set_option maxHeartbeats 0 in
lemma Zmm : Zd Zg Zfi := capStep Zq (Zk 230 801 0 (Zb Zh 139 (unW 0x395ba5b9bdd320feddddb3bfd0001ffdd3c3c8a2dfdb3ce0f3b225f1df280f20c2021dd032c324b22bcf21df1be0f5becbcbce8f0cd2fedec497df012df80f0cb4f9325bdb5b403df642df63bbcf80f0cdd0001ffd2fd2f3b2420001ffad2f497dfccd2f60c73adf150f15b1141710150f8b180f0cb4f95b245b49b05b6c50f5699f2d71f9c371f9c80f0c8cf99f99f3b28a0001ffa99fc72dfff2df99f6 20))) (by decide +kernel)
def Zfj : List Zi := Zl Ze 512 9 [0x100303258040506806,0x10030308c040506806,0x80301c040506806,0x801830040506806,0x100308018040506806,0x31e818040506806,0x100329818040506806,0x100310018040506806,0x80c018040506806,0x4e03030080a044a806,0x4203030080a042c806,0x80181804052c806,0x3003030080a0438006,0x801818040538006,0x3038080a0449806]
set_option maxHeartbeats 0 in
lemma Zmn : Zd Zg Zfj := capStep Zq (Zk 230 801 0 (Zb Zh 123 (unW 0xc110d3b0d14c0d3b0d1710b131df0918df014dd0e03dd3db331c539c3b1dd79f3b280df280df33db35312dd03df430c1b3b99f6cfc2f33b1dd3bfcffcf520001ffed11effcf3bfcf25ba4f603df3262df11d0fdc31f4fdc11db115b8cf3620001ff91f14cdd93b0e9db93b20e1dd6c3e1db1fba03df14c5bddedddddd2fdf 16))) (by decide +kernel)
def Zfk : List Zi := Zl Ze 512 9 [0x801818040549806,0x30308c0a9702006,0x3030080b2702006,0x3030080b2802006,0x30308c0ade02006,0x6060101468df02006,0x3030080adf02006,0x3030080a5e02006,0x3030080b2902006,0x60601014689802006,0x3030080a9802006,0x3030080a6402006,0x3030080b2a02006,0x606038080a3402006,0x4e03030080a3402006]
set_option maxHeartbeats 0 in
lemma Zmo : Zd Zg Zfk := capStep Zq (Zk 230 801 0 (Zb Zh 220 (unW 0x22bfb3ff0f103df6e4f4d0da3df1212afc00001ff035b873aab05b7a0366a13df2bf2bf65b813aab2bf63962df1c2bf3680f0c9813aab5b263362d2f7121373aab117a1366fb7ac73b5b8733713dfaabac63fb0001ff720f78bac38b368b1dcf7713b1331aab176373136070757241ef7241ef07202eed320f722ed3ed922df9b03589b669baab9b26353680f0cb4f2b89b669baab9b2c635536413df7007a2eed3bc523edcc0001ff3b83b0d3b14c2c3b990e3db33 23))) (by decide +kernel)
def Zfl : List Zi := Zl Ze 512 9 [0x3030ac0a3402006,0x3100180a3402006,0x3030080b2b02006,0x606010145c8302006,0x3030080a8302006,0x3038080a7102006,0x1003030080a7102006,0x3030080a6c02006,0x3030080acd02006,0x3038080a0e02006,0x6603030080a0e02006,0x1003030080a0e02006,0x30305c0a0e02006,0x3030080b2c02006,0x3030080b2d02006]
set_option maxHeartbeats 0 in
lemma Zmp : Zd Zg Zfl := capStep Zq (Zk 230 801 0 (Zb Zh 257 (unW 0xe5fe5f131314aab0e1db1636680f0c1314aab11638b36222df8bf2f39f8b9714713df039f338b94b18ba42df8b39f33531df122df1bcbcb51bf13df33559fcb11ef022dfcb323df59959f12df0b0c1c2b3b0b72b423df80b90b10b8b0b2b0b1993581449aab9639842df3936bc80f0cb4f2b81445baab2bf13df639c0e53536bc431df11fb20e1391f30ccb101868df3b151570e18e6f158ba9f10b10131441aab1163c13df77f3136112df20905f80f0c1441aab11630b8b313667f70e07dcf70d1f58f7540001ff700bc77047b70025203df8b5020f89f6d5fd5f6d5fd5f6 28))) (by decide +kernel)
def Zfm : List Zi := Zl Ze 512 9 [0x606010145c3802006,0x606118080a3802006,0x606970080a3802006,0x1003030080a3802006,0x4203030080a3802006,0x8030080a3802006,0x6064b0080a4f02006,0x1003030080a4f02006,0x606010940a2e02006,0x606010a40a2e02006,0x606038080a2e02006,0x6ac030080a2e02006,0x610030080a2e02006,0x3003030080a2e02006,0x8403030080a2e02006]
set_option maxHeartbeats 0 in
lemma Zmq : Zd Zg Zfm := capStep Zq (Zk 230 801 0 (Zb Zh 103 (unW 0x1b4d8980f980fa12df564f5f0f403df9c6bcf812df8cc9a0001ff07f9c2df91f5cb81e9bc512df4d0112195b004df1b2ddc2c2adb312dfa4f63ff4f4adb831df1b1b5c23df23372dfe4fbcf42bf313dfb42df631df280f20cb4f2012c09dd035292d923df282df731df9823df30c577f0c45bed4af212df25b 16))) (by decide +kernel)
def Zfn : List Zi := Zl Ze 512 9 [0x3030d80a2e02006,0x3030080b2f02006,0x3030080a7702006,0x303008161602006,0x3030082a1602006,0x606238080a1602006,0x1006038080a1602006,0x606060080a1602006,0x3060080a1602006,0x31a8080a1602006,0x6203030080a1602006,0x6603030080a1602006,0x3030f80a1602006,0x3030d80a1602006,0x30305c0a1602006]
set_option maxHeartbeats 0 in
lemma Zmr : Zd Zg Zfn := capStep Zq (Zk 230 801 0 (Zb Zh 242 (unW 0x1b0e097140e0e0fbc4b00ec331b5055b48b49b50e0fbc566ec66302df5d3f5b23df4149ba6fd3f1e320f566ec331b20d599bcec102df5cba23df336e4fec1b1e09414700e0fbc8b00ec17bff1df20029212020e0fbc304df22ec12ef1df02151404df5ec931dfdf1df11bc2df3204df4b7dfcf1df55b413dfbcec0bf1df0d1f00923df4bd40e0bcfd00ec07b0af1df202f0f2d13df20201ee0fbc104df22ec22902df20e025814aab0bb0001ffac2dfdb0bcfd0e630e6497df667af05005a5814aab063bc0e5036060c12df2025b4949b205b99b01e6 27))) (by decide +kernel)
def Zfo : List Zi := Zl Ze 512 9 [0x60f0301c0a1602006,0x3078180a1602006,0x30300816af02006,0x303008161302006,0x100303008161302006,0x1808161302006,0x801808161302006,0x3030082a1e02006,0x18082a1e02006,0x303008326b02006,0x30301c041c02006,0x3078180e1c02006,0x801818041902006,0x1818044102006,0x5001818044102006]
set_option maxHeartbeats 0 in
lemma Zms : Zd Zg Zfo := capStep Zq (Zk 230 801 0 (Zb Zh 347 (unW 0xb1df0e01b01b553df6e0e62df9e1df3b64f0bd0bd03c01b633df0e040f040f1e03bd9fbdbd0bd0732df040fc31df00881f06b6b404702c005af1e01af4bdc2df6b00db007b55f58ffe1df2d40c4d44d1f462f23f0b5f943df434f0dc0001ff60f4052df4a43df7bee1df4d442d40cd1f2e462f23f0b5f4843df34f02e0001ff44bd7b59fde1df2b80f2d3d0df0cacf27df2b02b2bbd82b443d0df7034f3d0df0a2df04b2b2b0b7bcb2d1df4cd0dfdc03c4cd0df03c58fcd0df462f0dd0001ff400dc0077f3c662df4cd0df543df0cb62fb3f07d0001ff3d1df62f4443dfd1fd1f44dc1a7df0e43bbd0df2e484fdc0ec0001ff4f42dfbdbd7bb31df0fd1df0e02cdc00433df03c0dbdc0dc95f0bb0bb1cbd1df081fdc03c0fb03c48f02f07b0001ff0ad0001ff0e0dc0068f3cbb0bb7d0bb833dfbb0bba31dfdd1df05d0f0001ff1a7dffc0cc2dfdc00fcbad1df3ccb081fdc1a7df04f0720001ff3bfccc0001ff072fef0001ff02b2dfdc240fcdbbe8f3af2b141ef00bd1b1b0f311ef0e016f0033df020bb02702df2e05b407e13df11e0e0fbc08b0ec17b602df4d101604df8bec 53))) (by decide +kernel)
def Zfp : List Zi := Zl Ze 512 9 [0x303009600b02006,0x3030084a0b02006,0x1003030084a0b02006,0x303008520b02006,0x100303008520b02006,0x303008720b02006,0x3030ac040b02006,0x30308c040b02006,0x3034c0040b02006,0x30301c040b02006,0x10030301c040b02006,0x80301c040b02006,0x303030040b02006,0x100303030040b02006,0x1830040b02006]
set_option maxHeartbeats 0 in
lemma Zmt : Zd Zg Zfp := capStep Zq (Zk 230 801 0 (Zb Zh 252 (unW 0x5e1df3bb3f0750001ff09f05e0001ff03c05d5d0026af2ab2df20203b2673df20200e2241df2273dffc01d2df00f4e1df3b72f3bfc06cf1cda0001ff0063df05d05d2ab2df240fb8f2283df26c141df3e1df04f02f0c650001ff29f2cce0001fffccb55f27f7a2df40fdbfc71f473dfc22df041dfae0001ff0d08b0001fff6f8a2df2e1df4d3b04f0c250001ffccda0001ff037ffcb33df0fcfc8b2df240f71fa7f02f20010f01bf63df00dc63f0f311ef0020dc0d42df02033f021b2cb002004ced01e200cb07d2e020220f020e016f0063df1e0220202e31df563dfeafdcdddb1e1df80f2d3b004f4a0001ff2cacfdcdc016f2c240f71fc63df2d31df1bcba4f2063df2c63fdb0e1df1ca4f04f03b06f7d63f63f0640001fff4f240f96fa63df29c1df0e010f01b1b0065f002b1b043df033f200bc297df02 40))) (by decide +kernel)
def Zfq : List Zi := Zl Ze 512 9 [0x801830040b02006,0x308018040b02006,0x100308018040b02006,0x329818040b02006,0x398818040b02006,0x310018040b02006,0x1801818040b02006,0x4401818040b02006,0x2101818040b02006,0x4b01818040b02006,0x4201818040b02006,0x9901818040b02006,0x1818044902006,0x801818044902006,0x303009a61502006]
set_option maxHeartbeats 0 in
lemma Zmu : Zd Zg Zfq := capStep Zq (Zk 230 801 0 (Zb Zh 271 (unW 0x8c1df00d1f0330df41d0001ffbd04330df002b543dfbd033f0e0017df07b841df2021b21b393df252c210f20e03b21cfdb05222b3b0b1e502b02b0b552310001ff20b55207e5004f2080f80f080f04f918df223c4d3b04f0b60001ff80f03c80f3c240f80f3b2021b2c73df0c2c00c000c4cdb2d82df0e2001b0a73df0c2d3b0e0f7f000c00200c0482df0208e0df2021b203f71f2e3f2071f71f0e0f71f0ee0fbc223c3bf2f71f0260001ff71f03c71f3c240f71f9c3b23c0019f0a4f04f00743df1e021e0b7f02142df0010f002b1a7df04f063f200202383df20f4f2dcdc00d0f04f2918df22541df2cb81f1c473dfb7f2d2df91f7e1df3bf0ff2f075f96f07dd33df240fbb2df91f04f2104df341df20273df202c0e03b21d2dfdb00e2 36))) (by decide +kernel)
def Zfr : List Zi := Zl Ze 512 9 [0x30300a641502006,0x30301c041502006,0x1801818041502006,0x801818041502006,0x801818045602006,0x80181804a902006,0x100303008e60502006,0x307818e60502006,0x306008ca0502006,0x100306008ca0502006,0x100303008ca0502006,0x1003038084a0502006,0x8038084a0502006,0x3060084a0502006,0x1003060084a0502006]
set_option maxHeartbeats 0 in
lemma Zmv : Zd Zg Zfr := capStep Zq (Zk 230 801 0 (Zb Zh 253 (unW 0x251df1a4f212c2a30001ff63fdb8a4f143b14141163f63f01f4f1196f9a3df16c151df0c1411a30001ff163f110edb118a3df1051dfecf70d0163df1dbe41df112c063df63fdb21fd41df1a4f2c830001ff63fdb21f7a4f103b1163f63f01f4f1196f21f21f7a3df10cecfecf73adf44163f63f075a11ef1174ecf21f21f8b7c41df1e53df63fdddb21fb41df208f93df26b6b472c210f20e03b26bdb00e2a41df2041b21bc93df402cd1f210f20e03b26d2dfdb00e2941df0041b01b993df400d1f0f7f1e03b05d2dfdb007bd22df3c4bd71f4893df3bbd71fd1f03c71f3c0d03df71f9c3b7b3c5d1df4d440cd1f2e462fb20001ff0bd0df993df65f03a2df71f4bd7b7c1df00d1f0330df4793df62f040052bdf62fdb117df0e07b52bdf 36))) (by decide +kernel)
def Zfs : List Zi := Zl Ze 512 9 [0x6203030084a0502006,0x30781c4a0502006,0x303808b80502006,0x100303008b80502006,0x100603808520502006,0x306008520502006,0x100306008520502006,0x63d03008520502006,0x620303008520502006,0x420303150520502006,0x62030300a660502006,0x100303008b00502006,0x2101818b00502006,0x100603808720502006,0x60606008720502006]
set_option maxHeartbeats 0 in
lemma Zmw : Zd Zg Zfs := capStep Zq (Zk 230 801 0 (Zb Zh 150 (unW 0x10af51df2d12c7d2dfdb73b2d2da2d7893df3bac2dacdca013df2d53b2d3b2d5ace51df19fa2a2c663dfdcdddbdb9be4f3bed11efdceaf2d2dd2fdf46e11efdce5f2c92d2adcdcaddba51dfeafb30001ffdcdddb2c2d3b09919dcdc092c21aa3df21b5a11ef0d02c1b7df9dddb851df1b19fa4a2c340001ff63fdb0c408f474ac763f71a3df74491f8b0c08f2e4ecf4ecf163f11ecf114ecf1411a4f4aed11ef63f 21))) (by decide +kernel)
def Zft : List Zi := Zl Ze 512 9 [0x306008720502006,0x30308c720502006,0x2101818720502006,0x4b01818720502006,0x1818860502006,0x801818860502006,0x303808fe0502006,0x100303008fe0502006,0x303360040502006,0x6203030f8040502006,0x3034d0040502006,0x303a00040502006,0x100303200040502006,0x3034d4040502006,0x303974040502006]
set_option maxHeartbeats 0 in
lemma Zmx : Zd Zg Zft := capStep Zq (Zk 230 801 0 (Zb Zh 241 (unW 0xa241efa241ef440c482b2b8a3df121f21f791f0b80f840c646ab4f2bab9b2c2321f21f521f21fa64bc361df1149b2c820001ff3868df2e40c0e480e1f4f121f21f54780f0c646a1ab9b2c13421f21fa64459b45ed11ef3489b1c3df39b3a130dfab9ba3a6161df90d4a2c863dfdcdb2d408f408f408f49dc70d74061df271b21b19f2a2c2763df20e03b24e0001ffdb05472df29bbc22771ea02b72b7aa2ee0001ff77aa205bc577aa52b0e522d2d422d00ed2d0eed7d29b2ed02d2da2d702d0a22d582df055270a1eed3ed55ed0e09010e0221202 27))) (by decide +kernel)
def Zfu : List Zi := Zl Ze 512 9 [0x100303174040502006,0x606701d0040502006,0x1003031d0040502006,0x100303188040502006,0x3034d8040502006,0x1006038ac040502006,0x606060ac040502006,0x3060ac040502006,0x6203030ac040502006,0x6603030ac040502006,0x3034dc040502006,0x6062a384040502006,0x303384040502006,0x303a04040502006,0x100303204040502006]
set_option maxHeartbeats 0 in
lemma Zmy : Zd Zg Zfu := capStep Zq (Zk 230 801 0 (Zb Zh 156 (unW 0x861df11471dcf3d63df308f2e40c1e481e188b41347313a1ab17a3721f21f5670721f80f0c343a1ab11a3421f21f5600d49b2c420f49b9b4d5f09012e021221f20f020149b421f20f761df12c0c9d2df120f0e0001ff9b3489b069b6a0ab9b232a620f9b9b661dfc7f59b2cc63dfdd39be4fccf561df9eaf2b63dfdd30e0001ff2c2d29b461dfa241ef1bc7f49b2ca63df321f 19))) (by decide +kernel)
def Zfv : List Zi := Zl Ze 512 9 [0x3034e0040502006,0x3034e4040502006,0x3034e8040502006,0x66030305c040502006,0x6062a11c040502006,0x6069d91c040502006,0x30030311c040502006,0x10030311c040502006,0x80311c040502006,0x30333c040502006,0x60603950040502006,0x303340040502006,0x10060388c040502006,0x6060608c040502006,0x30608c040502006]
set_option maxHeartbeats 0 in
lemma Zmz : Zd Zg Zfv := capStep Zq (Zk 230 801 0 (Zb Zh 163 (unW 0x2921002004c4ced014c0e24c2147044c4ceda61df0c116cfd0fdf2487730ea0ab0a803df7d2fdfaa0bc565254d1124095b64818b3ac70dfabc70df5a35a62df565c70df280f2142c2009dd3dd0dd961df9e63dfdd39c5b25b00d479472c934879393a9ab9a35634373a1ab117a156580f340c3a1ab11a356 15))) (by decide +kernel)
def Zfw : List Zi := Zl Ze 512 9 [0x62030308c040502006,0x66030308c040502006,0x303380040502006,0x30601c040502006,0x10030601c040502006,0x80601c040502006,0x31a81c040502006,0x6570301c040502006,0x10240301c040502006,0x100f0301c040502006,0x62030301c040502006,0x4e030301c040502006,0xa0030301c040502006,0x310301c040502006,0x270301c040502006]
set_option maxHeartbeats 0 in
lemma ZmA : Zd Zg Zfw := capStep Zq (Zk 230 801 0 (Zb Zh 158 (unW 0x4d780c7775faacac7da3df65f75f682df768bac4d3b80c11ed11ef1e131b3df62b1df10d0453df87b2f4c2f83b7d3df071df0c10c15a11efbe0001ff1dd2dfdb752dff61df6b12b0001ffaa2dfe911ef74d843d3df4e42df20f08f440c480e47102e148b16ce61df0c0e12c240001ff111d1e1db10b3df1d61df0d0120001ff1990d3b10c1797f10110118110b6b3df15c1df234814a0ab05b9db05629b20d4794ced45ba3dfed 21))) (by decide +kernel)
def Zfx : List Zi := Zl Ze 512 9 [0x10180301c040502006,0x500301c040502006,0x330301c040502006,0x88080301c040502006,0x42080301c040502006,0x96080301c040502006,0x63d0801c040502006,0x10030801c040502006,0x80801c040502006,0x84031e81c040502006,0x330181c040502006,0xe20181c040502006,0x3032c4040502006,0x6203032c4040502006,0x3032b4040502006]
set_option maxHeartbeats 0 in
lemma ZmB : Zd Zg Zfx := capStep Zq (Zk 230 801 0 (Zb Zh 169 (unW 0x76877417a1ab0e137563b1f9f3b381414a1ab0e132b3df56808f7490d08f910d08f43b08f70d0e90d9980d13b3b0d0141ef10d4ddc14dad6ca71df72f0cebf8d0001ff2cef0001ff53f53fdc0001ff6b19a2df4bdb53f91f204dfe22df971dfbb0001ff0dae0001ff34f8c0001ff1be5f6b1dc1ca2df471df10c2dc93df0c59ff82df371df0c710c2d993df0c19d0001ff782df9e0df271df103f393df71ffd2df9c0d0d810c0d112c0d0e10d136b0d6c3b1df810c71a553df1e137171df10d71f13b0001ffba2df9c 26))) (by decide +kernel)
def Zfy : List Zi := Zl Ze 512 9 [0x4e03032b4040502006,0x100303208040502006,0x303148040502006,0xa00303148040502006,0x1948040502006,0x5001948040502006,0x63a03030040502006,0x62803030040502006,0x300303030040502006,0x880303030040502006,0x420303030040502006,0x960303030040502006,0x31d030040502006,0x10031d030040502006,0x308030040502006]
set_option maxHeartbeats 0 in
lemma ZmC : Zd Zg Zfy := capStep Zq (Zk 230 801 0 (Zb Zh 183 (unW 0x3b9806cfb40001ff96f0d60dfd60df218691f404df240001fffb1df2cb60f4afff0001ff02f2f0001ff572dfe6f1bdb1df3b90b0250001ffb40001ff96f09c0df9c0df210b9e6f1221f9c0df6e0001ff210c0c04d93df4c4c092df010c470c2d04a93df982dfae0df2103f09c0001ff3b151b2f9c01011b43dfe52dfcb1df6b16d3df115b1df0107700753df2e0110f62df3b107dc3df07090780df10700e107013b98b1070780df014b1df7170653df713877417a71ab171137156dbf1211573df19377b2f882dfc2f 26))) (by decide +kernel)
def Zfz : List Zi := Zl Ze 512 9 [0x100308030040502006,0x31e830040502006,0x329830040502006,0x314030040502006,0x310030040502006,0x1801830040502006,0x3301830040502006,0x4401830040502006,0x2101830040502006,0x4b01830040502006,0x4201830040502006,0x9901830040502006,0x100303198040502006,0x1998040502006,0x801998040502006]
set_option maxHeartbeats 0 in
lemma ZmD : Zd Zg Zfz := capStep Zq (Zk 230 801 0 (Zb Zh 266 (unW 0x581df2214f211252c2973df20e03b19db05223b11e502b02b15520e155217e5481df2112111cf934d204d021b204d0d0f4d0ed0f22d0f4d84d094d9094d9214d3b20c2c02e93df200c004c0c4cdb4c2192df0e24c0780df010c2d3b0e0b93df000c00210c0a82df020be0df2203f2002e3f2071f0e0fbc220d3b1092c900e92113b23b10250001ff1d3df03c71f3c219c3b23c0900a0f43df0e0dcf2180046f02342df0909a4f100c43df2e021401064f020242df21211f4f2dcdc110ed0f3d0fd0f21d0fe5fe5f21211f4f2dcdc0e1ad11db1211281df2cbc7f6b773df7f2df6b 29))) (by decide +kernel)
def ZfA : List Zi := Zl Ze 512 9 [0x1003030d4040502006,0x18018d4040502006,0x8018d4040502006,0x1003031d4040502006,0x8019d4040502006,0x39e018040502006,0x620359018040502006,0x32b818040502006,0x6e317818040502006,0x100317818040502006,0x817818040502006,0x63d12018040502006,0x100312018040502006,0x31f818040502006,0x10031f818040502006]
set_option maxHeartbeats 0 in
lemma ZmE : Zd Zg ZfA := capStep Zq (Zk 230 801 0 (Zb Zh 222 (unW 0xb40001ff3c1df6b81f36f20183df36e2df1b1c1df3874f814f260001ff145d3df4a96fabf60dff60df230c2df562504dfd81df592f6b77f6f0001ff06f3fe0001ff672dfe911efe5f516b3dfdc14e2df16cc81df8160001ff10c5d0001ff2c96fb4ff73dfe60dfe60df5b34a0001ff6bfb2dfdbe60df5bc032dfb81df90e73df5b39ab1df6b90dc5b9688743d3df7a77abacac7233d0001ffa3f56852df6721f21f8bac8b81e13831414a96fab0e131561981df2414f211402c02d73df20e03b19db00e2881df411411dcf0c73df93781df04780df011470e0b73df1e03b19db007bf22df4147b2f03c71f3c019c3b7b3c681df711471a4f0a73df93 32))) (by decide +kernel)
def ZfB : List Zi := Zl Ze 512 9 [0x10031d018040502006,0x620308018040502006,0x39e818040502006,0x100333818040502006,0x833818040502006,0x30031e818040502006,0x620329818040502006,0x371818040502006,0x6e420018040502006,0x100320018040502006,0x820018040502006,0x366018040502006,0x620310018040502006,0x372018040502006,0x13e01818040502006]
set_option maxHeartbeats 0 in
lemma ZmF : Zd Zg ZfB := capStep Zq (Zk 230 801 0 (Zb Zh 208 (unW 0x8770eaab0e88f0e30e68b1df238814f214af4fab410001ff2005bad6b2db056281bee0001ff4a4f053df69b1df038814f010404a0ab743df0e0230056442df291df0801402c1e05b38e2df6b0db0132df391df9eaf0483df5b397b1df092d0253df5b93af238814f214af4fabdcdc005bad6b2db0562811dcd0fe5f513bdc1ad9cccffb28110c2cf4f20e13ad11db11191df1640001ff13ade5fe5f383780df17417a7abdcdc0e13115681be2f1b1b3df91ff40001ff0c1df56b6b9c0df36f2283df30f0001ff772dfe6f 26))) (by decide +kernel)
def ZfC : List Zi := Zl Ze 512 9 [0x13f01818040502006,0x14001818040502006,0xae01818040502006,0x14101818040502006,0x14201818040502006,0x14301818040502006,0x14401818040502006,0x14501818040502006,0x9001818040502006,0x30301c7c0502006,0x31018187c0502006,0x18018187c0502006,0x8018187c0502006,0x30301e8c0502006,0x2101818c40502006]
set_option maxHeartbeats 0 in
lemma ZmG : Zd Zg ZfC := capStep Zq (Zk 230 801 0 (Zb Zh 269 (unW 0xb2f2db2f2d42d7b2f2d690df690df2db2f2d5b2d89f690dfd5f4d440c2e4102e1489f89f8b64791df2419f21149b2ca6f583df20e8c2e35634149ba6fb9f71fb9f539c0e641149b9ba6f0e3bf0e30e64d440c2e41a6f1e13456ce0df28b3f21d7f4a2a2c0ab293df21e03b22e2dfdb05626bc0e2de0df08f6f0771eaeafaa7ab193df1e0a2305606bc50ba1df0814f0114a2cab953df1e00e356fb3b814f3b10d3b14a2cab0e460df0e356da1df08bd0001ff0114aed11efabc20001ff1e00e3568780df3b70d3b70eaab0e90e35681ca3df4aed11efb2fab1e3c23df2df1e6c2f1e68770ea7ab0e92310e68114aed11efab0e710df0e30e6 32))) (by decide +kernel)
def ZfD : List Zi := Zl Ze 512 9 [0x30301c6c0502006,0x18018186c0502006,0x8018186c0502006,0x801818940502006,0x2701818560502006,0x30301db20502006,0x30301c2e0502006,0x18018182e0502006,0x33018182e0502006,0x8018182e0502006,0x3078d40e0502006,0x60f120180e0502006,0x3003078180e0502006,0x1003078180e0502006,0x8078180e0502006]
set_option maxHeartbeats 0 in
lemma ZmH : Zd Zg ZfD := capStep Zq (Zk 230 801 0 (Zb Zh 223 (unW 0x6cd91df0c7113c0001ffdd0001ff0e1ce2df2e1a52dfcc3df1c91df10d930001ff195b4868df9c4d410c08f0e4102e1442d3df1a91df075af01140e0f30001ff1e02e307b371b91d9fdf9149900e90e38b7b714b2f0d70df71fd70df039c97bd70df4d470c2e4101e1348b14d440c2e4101e1349c3df18b5570ed40df2ff2df20f20f620f20f689f6d5f991df241b21bc7f49b2c2df0001ff20e0b7f29e2df002622891df241b2919f49b2c29f0001ff20e05b2900562248b8b49b550e570df502fef2df9c6689f66d5f4d440c2e4b4f905b4c3df925b8b489f89f564 28))) (by decide +kernel)
def ZfE : List Zi := Zl Ze 512 9 [0x3078400e0502006,0x420183c0e0502006,0x314018180502006,0x100314018180502006,0x18a0180502006,0x8018a0180502006,0x3508bc0c0502006,0x3078900c0502006,0x3078f40c0502006,0x180183c0c0502006,0x80183c0c0502006,0x8018a00c0502006,0x27018800c0502006,0x3038080a0e02026,0x4203030080a0e02026]
set_option maxHeartbeats 0 in
lemma ZmI : Zd Zg ZfE := capStep Zq (Zk 230 801 0 (Zb Zh 292 (unW 0x10c2d0cf1cbd3df4cd0ffd30cfd322df0c6c10cf10bb60001ff91ad114c6c91161f0e1f0f1f3df112b11e7d1f250df1d0001ff7250df250df058f8d0001ff4b2f4c2fc62df7b77250df1a1df04004ac0df01100093df2e0910fe2df90e07b0432df0a1df040075af01100f83df2e05b10ee2df90e07b0332df4b2f71b2f0580df71fb2f580df013c2df9c5b7bb2f580dfe5fe5f0441170d3df1100dcdc1e1de2df0e100118b441b2d3df71a43df00e0df0e0df016e0001ff5bc52df10e0df8b0c7474b4f405b94d3df05b95457bbcf91df1e010e83df2e0910ef0001ff90e0fb0001ff0232df0991090e43df00ac0df101011b1f1011d3df90ccd52dfec3df10ac0df01e91df0116af0e910194d43df0101e14062df13f1e2f1408f4d9b29df4d45b10d4d5b4868df4d442f0c0e44bf4bfcc3df15a2df47b91f604df 40))) (by decide +kernel)
def ZfF : List Zi := Zl Ze 512 9 [0x3080080a0e02026,0x3100080a0e02026,0x3080080a1602026,0x801818040507026,0x181804056d012,0x3030080a0e36012,0x30301c040548812,0x1818040548812,0x30305c040507012,0x30308c040507012,0x30301c040507012,0x181c040507012,0x3301818040507012,0x801818040507012,0x2101818040507012]
set_option maxHeartbeats 0 in
lemma ZmJ : Zd Zg ZfF := capStep Zq (Zk 230 801 0 (Zb Zh 304 (unW 0x54b60ffd10c60f0c2d558b2bc0ffd690df0c690df55ae3dffd50c5fd30cfb200001ff722df4bfbcb11cc0f1fd52c2bfbc0f0ea1f5cb7e3df1e3cb11ef33622df4bcb916f3df91fd52c2b0e95990e3522df0c74f8bf0f61f12ba9f2ba9f12b8b0b90b10b8b0b2b1ccb0e1a7f12b10b10b4d30f10c30f1c1f18b530f12b130f152e1351bfd94b14bc80df2bc80df1e54c4ced334c4c8b7dfd951fd8b4b139f2b39ffd8b50e8b1e34b11e52b2b4b2b17e57e34d0b10c1b60001ff18b512b10b51e13580f90cb4f2b9c0e54b184f5952b2b23fbc81f3575e3df71ea2b2b72b7aa5577aa557e3fb300001ff422df4b96c914c2c1c6ca1fa1f96c1e3cb11ef30bbc2b4b91f92f4b8be0f4b4bea11ef4b0b90cf23f4b2bdcf4b4b0b1b4c4c4b4c4c0e4b54b0b94b2b91f2e3df4b4c0e4bea11ef4b 39))) (by decide +kernel)
def ZfG : List Zi := Zl Ze 512 9 [0x18182e0507012,0x30801c04050b012,0x10030801804050b012]
set_option maxHeartbeats 0 in
lemma ZmK : Zd Zg ZfG := capStep Zq (Zk 230 801 0 (Zb Zh 54 (unW 0xaa1df1bbccb1b64f391f4bbcf85f0b0c8bccea11ef2b2ba9f30f0b0b91f204dfec30f14be0f822df4b84f1fd94b139f94b39f1fd39f8b94b18b6e3df8b39f7e3 8))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZtH : List Zi := (((((ZhG ++ (ZhH ++ ZhI)) ++ (ZhJ ++ (ZhK ++ ZhL))) ++ ((ZhM ++ (ZhN ++ ZhO)) ++ (ZhP ++ (ZeV ++ ZeW)))) ++ (((ZeX ++ (ZeY ++ ZeZ)) ++ (Zfa ++ (Zfb ++ Zfc))) ++ ((Zfd ++ (Zfe ++ Zff)) ++ (Zfg ++ (Zfh ++ Zfi))))) ++ ((((Zfj ++ (Zfk ++ Zfl)) ++ (Zfm ++ (Zfn ++ Zfo))) ++ ((Zfp ++ (Zfq ++ Zfr)) ++ (Zfs ++ (Zft ++ Zfu)))) ++ (((Zfv ++ (Zfw ++ Zfx)) ++ (Zfy ++ (Zfz ++ ZfA))) ++ ((ZfB ++ (ZfC ++ ZfD)) ++ (ZfE ++ (ZfF ++ ZfG))))))
set_option maxRecDepth 16384 in
lemma Zac : Zd Zg ZtH := (Za (Za (Za (Za (Za ZnZ (Za Zoa Zob)) (Za Zoc (Za Zod Zoe))) (Za (Za Zof (Za Zog Zoh)) (Za Zoi (Za ZlZ Zma)))) (Za (Za (Za Zmb (Za Zmc Zmd)) (Za Zme (Za Zmf Zmg))) (Za (Za Zmh (Za Zmi Zmj)) (Za Zmk (Za Zml Zmm))))) (Za (Za (Za (Za Zmn (Za Zmo Zmp)) (Za Zmq (Za Zmr Zms))) (Za (Za Zmt (Za Zmu Zmv)) (Za Zmw (Za Zmx Zmy)))) (Za (Za (Za Zmz (Za ZmA ZmB)) (Za ZmC (Za ZmD ZmE))) (Za (Za ZmF (Za ZmG ZmH)) (Za ZmI (Za ZmJ ZmK))))))
def ZfH : List Zi := Zl Ze 512 10 [0x3030080a0400829,0x1003030080a0400829,0x606010142c040087d,0x3030080a040087d,0x3030080a0400d1e,0x3030080a0400b6e,0x3030080a0400b72,0x606010142c0400852,0x606010940a0400852,0x606010a40a0400852,0x6061f0080a0400852,0x606158080a0400852,0x606118080a0400852,0x606038080a0400852,0x6b2030080a0400852]
set_option maxHeartbeats 0 in
lemma ZmL : Zd Zg ZfH := capStep Zac (Zk 230 708 0 (Zb Zh 570 (unW 0x4b116d583fab11451df0e315f0e6e1f36353df1e34433b10df352f12f17c174f16d51ab11b23f1134f11315f241df56e1f10b1c940001ff11881185f11313473df4172b16d141df6d16d820dfab820df820df290fc6f338cadf566d737df35113df37344330359b59b6d420dfab9be41df536d15f7dedffcedf66737df56bf2df6764466066d9b6d9b6d9b6d9b6bfab9ba6f9bd41df1e315f1e6e1f36de2df341e3a6f3b0f35fb8f54b5230df31f31fab50c01ef61f8df41df52315f7dedf7dedf56e1f551811ef66f1811ef9b79beb49bace2df59b3a3b6f9b15bf1542f5125f25fab5a41dfc4f1315f83f56e1f555d2df9b83f883f9b449ba449b3a387f9b960001ff526f5c31df5155ab26f23235323565656566c330f3692df533d3f34b17b9b4b9bc10dfd10df4bd10df17b9b1b5e35e69d3380e3eb41e3ab0e34b17b9b4b9b710df910df4b910df1710df9ba31df5e36e6331b0e3eb41e3ab0e3771ea88f700df88f700df788fa3d5e35e60e3a63df0e380e373fab73f0e30bcd1b50b526f430df26f430df2b26f5c0fcb0b12fc0f526f05f430df51b50b0e52b55c31ef74fcd50b0e526f592ffb50b0b1e502b02b0b1e51c0e50b4e52b52f2f20b55205f06e55c31efae572f2fb1cfbcb3b1bc8f84f21b008dcb01c10f2fbcc70f0070f3c070f70f001bcb2cb85f23d0270f0f9f2f50001ff23b2d4f20200e26c3b72f66f20270f02d11df2fc1df22a3ffbc8f51fd60001ff55f92f10f70f70f10f70f70f10f70f70f560001ff64fcb7afa3f3dd50001ff10f70f70ff9ff50001ffb7fe9f51fe3f10f70ff2fd8f43f72f37f860001ff65fc8f70f10f70f9f0dfec1df81fcb 77))) (by decide +kernel)
def ZfI : List Zi := Zl Ze 512 10 [0x610030080a0400852,0x653030080a0400852,0x620030080a0400852,0x6203030080a0400852,0x3003030080a0400852,0x1003030080a0400852,0x4203030080a0400852,0x8403030080a0400852,0x3030f80a0400852,0x3030080a1600852,0x801818040500852,0x3030080a1602052,0x3030080a0400d22,0x3030080a0400d26,0x3030080a041b846]
set_option maxHeartbeats 0 in
lemma ZmM : Zd Zg ZfI := capStep Zac (Zk 230 708 0 (Zb Zh 563 (unW 0x4e7bbac7ac1e72161df1e72bb0e6fd21ef73e68b1e645f80e673f1e6880e6771eabb5b7b40df7aa25b77aa2bb5e69d6680e673fab73f0e6962df63677aa7aabb97a40df7aa2177aa216683f5e6c63df0e673fab73f0e6562df6364b1054b5d3f26f4b26f1d3f55e2f510e5075fdf3e1f3cf7df3e1f3737df3e1f30f4df3e1f339d330f6e321b74fe2f1bcc2e3ff2f0c01ef48fc1f1b15f8cc8f10f8c10f10f8c10f10f8c10f522cc292f2d4f28c264f760001ff397f85f3f2f66f3d38c10f35c31ef5c31ef0b0b1e5d3f26fd3f26f26f6e515f5575fdf6e1f6cf7df6e1f6737df6e1f60f4df6e1f66363663605f34b16d9b6d9ba6f6bfa6f6bf6bfa6f9bc51df3e315f335e6e1f363573df0e340e3a6f0e352f860001ff16d5b0fab2bb0f2b2384fb0f15f56e1f4b0b884b34b33b4b84b444b72b4b6d60f6d17c35f1b56dab560001ff6d330df7c330df330df6d3fe0001ff7c15f566d66de1f05446d36d33b7b77b446da07b720001ff22c0f2116d58dabe31df20e10f3323238c35675fdf323b36b3773df0338c35155ab720dfb04df720df0e53951df15ff1f667dedf7dedf675fdf563b60b6673df566b9f64b116d51811efab0e18f10f93f33851df315f0e6e1f360e385f3573dfde2df333bf36de2f6d5bf15ab660001ff6de20dfe20df308df751df6d34b6d15f566d67be1f4b5c0f4b886d36d384b446da04b216d5c4fab31f31f11224f337bf0c8df56cf7df32263df3834433035ccd60001ff5583fab620df620df551df534b15f45f663c9dfcf7df56d53df680e64466c9f6 72))) (by decide +kernel)
def ZfJ : List Zi := Zl Ze 512 10 [0x3030080a0409046,0x60601014080900846,0x60601014080d00846,0x60601014680400846,0x606038080a0400846,0x4e03030080a0400846,0x1003030080a0400846,0x3030ac0a0400846,0x3100180a0400846,0x3030080a1602046,0x3030080a04009da,0x606038080a04009a2,0x3030080a04009a2,0x606010140809008de,0x60601014080d008de]
set_option maxHeartbeats 0 in
lemma ZmN : Zd Zg ZfJ := capStep Zac (Zk 230 708 0 (Zb Zh 627 (unW 0xb0f7c191c4f8c4f147bb145f107f150001ff56b18df9b18df150f1d2f1df7df1df7df30b11336181924f8890f91091df417bb145f8870b1560b1470b10b1130b113360b17b9b7b9bbb5b0bc50df17b9b20e129b219e6eb41e6ab0e6a72df63652f5b17c11b17b9b1bb2e16c8a0001ff10b061df873df4172b0e141b45eb44bbb80df4b80dfb80df4b80df521b4cd452bb3e6fcedf43e6581df66d63df0e680e66bf41e6ab0e68bf6ab60b8b550b550630df0630df2b1e51b558b540e5630df527d28b552e1f059d630f5673f5565361e72b2b713f72b772b7c1fcc0e7cc72b2b5561df7b4e752b7b0b57b593df7a77a73f7308dfad62df7a70b45774bb2b72b0b42b52c61df70b452bbfcedf6d6f6fd21ef6d6f6d6f0e6d6f6fcedf6e73df1e673f66c62df66ce0df271b21b12f4a2a8dc0f88f60f21ebb60f2a61df3dbb562622d6f01e2373df226263b26b273f8c73f223d33d0e70ea788f0ef5fa260fb61df5e6d6fa6650e67673ff5f73f6b62df652f777c77ebcc7aac88fac772f1b2cbcc7756061df6d6f70bac8b1c3cf77887758f813df767673f2b73f7a62df77bba21c77aa88fbbe61df7abb66d6fa66556656b62df67673f073f1e6b0f7c6c650df650df7d271c4a88f650dfcbb8fd6f50fc8f650df1b5b71df56cbd32dfb61df5b4b173fd2f73f650dfd7f922dfe61df36af822dff0f3366cfb77ac7e3f24f7790f27f6ceb7c0fa88fac261df77d6f70bac8b58b56c8f7887773f2b73f7f6f100001ff73462df4e1df733642ffb7b5cb7b5bb450dfbb450df450df7b450df521b2460001ff252bb0e6fcedf43e6b40001ff667bedf3b1df2e673f669d66eb1e6 76))) (by decide +kernel)
def ZfK : List Zi := Zl Ze 512 10 [0x606118080a04008de,0x606038080a04008de,0x1003030080a04008de,0x4203030080a04008de,0x3080080a04008de,0x3030080a0400d2a,0x3030080a040097e,0x181804050217e,0x6060101408510084a,0x6060101408090084a,0x60601014080d0084a,0x606010145c040084a,0x606010142c040084a,0x606010940a040084a,0x606010a40a040084a]
set_option maxHeartbeats 0 in
lemma ZmO : Zd Zg ZfK := capStep Zac (Zk 230 708 0 (Zb Zh 597 (unW 0xb0f35f5b50b5ec4df931f31fbb58d25f1f0e5fa1df5569d79beb49baeb59b6a6b6f9b1b9b95bf0b542f5925f25fbb5c4f25f1f5583f5569d83f883f9b449ba449b6a687f9b382df9b621df5bb55b50b0e5bb05f93fdf5659d9d69d6e1f6630f6792df566d3f623500001ff2bb25b29252bb5b93dbbf1fda1df669d9d669d661f6a82df06601e6b0f7cec4df95b20b5b7b5bb5bf1f5b4af730001ff9dca1df5b564b161f50f5b5bd2f5ba5fa22df5b3340df5b5b3369e3f9924f0b290f95bf2f7b95bb9f1f90b7b0001ff730001ff9d620001ff956889174f4972b9f6f7e1df93472df99336870df3d7bfc6f527a1df50b5bb5f1f0e50e9d5679beb49ba09b3d03d3062df59b3368847882b0d0df80d0df84308df71b1b88472b0d0df0b688460b60b6884788bb2b82b84308df72f0f88472bb0b0e61e840e60b0e60b0e60b0e61e840e6ab0e60b636884788bb2b82b847218847217dedf660e80e67b6df660b660b0e61e840e6ab0e60b6ab6884788bb2b82b847261f88472bbfc01ef645f645f6fc01ef67badf645f61511ef645f2e683f4e68cb447c35f8b744d81df4d50df7cd50df8b417c464645f74470e46463b7b0e4a07b07bde0df28cb211478d259f20ebb9193dbb5645f6b0e20b226263b2028c22920001ff3252f887c1191df1471bb2e145f880b15670b0b110b11616470b0e149844bb4bbbb90fc6f7145f744646478b20e46460e4a0223 66))) (by decide +kernel)
def ZfL : List Zi := Zl Ze 512 10 [0x6061b0080a040084a,0x606158080a040084a,0x606118080a040084a,0x606038080a040084a,0x6ac030080a040084a,0x610030080a040084a,0x653030080a040084a,0x620030080a040084a,0x3003030080a040084a,0x1003030080a040084a,0x4203030080a040084a,0x8403030080a040084a,0x18030080a040084a,0x3030d80a040084a,0x180181804050204a]
set_option maxHeartbeats 0 in
lemma ZmP : Zd Zg ZfL := capStep Zac (Zk 230 708 0 (Zb Zh 540 (unW 0x50ba18df3bf1f5b5cc57bedf3bf1f50b552be05df3bf1f5b0b670df2b2b59d513f93fdf3bf1f5b0b9cd52b670df0b6cc1c62b670df613f642f5b7b9b7b9bbb5bbb9bf97b9b25b2929b2bbf1f4b1df6e69d6640e69bf0e61b0e65e50b2b0b1e520b552bba18df6f1f67bedf6f1f6e05df6f1f693fdf6f1f4e6b04df0e652f5b0b7b5b0f0b2bb0f2b29b0f56a18df3b0b42f9d80b4442f72b42f982df4b7bcc7b42f7c35f5b57b7b1c7b970df7c970df970df2f91df7c567b67bedf3b57b7b9d77b447ba07b07bee0df22cb29cb258d21a1df20ebb5b293dbb9d9d5693fdf3b229d26b2c73df0228c22d10001ff3250e0b2e52bbb2b2b51b2d91df565656560b6b73df566b9f6882df67b5b7b5bf0b57bcc7b2b2b308df2cb5b0001ff7bf1f0b5567b6140001ff7b7b9d887b67b687b447ba07b04b25b25c4f231f31fbbbb24f0b27bff1f0b25629d882616814427022355b7d5583f52b2b5cb991dfa18df5645f0e63c9df580e64466c9f61b60b5b5b7b583f0b2b2b299f1f0b2e69d0e644662b6682df652f5b0b7c9c0f5b7b5ec4df9bb5bfb925bf1f5b0be3fec0001ff5b56461df9d885b1885b616a73df45b72b5b582df125b242f7bbb2bbbb90fc6f52f1f1b55626229d72442626442a022359b59b7b2b59b59b27bedf56d6f669d76446606067b9b7b9b7b9b7b9b9bf7b9b7b9b29b29bf1f0b1df6e69d41e60606 64))) (by decide +kernel)
def ZfM : List Zi := Zl Ze 512 10 [0x3030080a04008ca,0x1003030080a04008ca,0x3030080a0400876,0x1818040502076,0x3030080a0400d2e,0x3030080a046e806,0x3030080a04a6006,0x606038080a0428806,0xa003030080a0428806,0x1003030080a0428806,0x30308c0a0428806,0x3030080a0454006,0x606038080a0415006,0x3030080a0415006,0x606010141c0404806]
set_option maxHeartbeats 0 in
lemma ZmQ : Zd Zg ZfM := capStep Zac (Zk 230 708 0 (Zb Zh 635 (unW 0x531df0b1cf0b2b0b9880b1470b2b710001ff24f30f390f336c3872df8b332b30b9893df4b0b10b8b0b2b2e3b0f4b17c12f5b4b1060df5b4bb90df1060dfb90dfc0f6e3eb41e3ab0e36c5bc0f4b12f0001ff661df060dfb90df33f93df350e352f5b17c1cc112f11060df1fb5b111e1df11f73df4172b1fbad1df1e93df10b14145440850df4850df1457d1df337bf33c6f40e315f33f63df0e380e36bf41e3ab0e359b49b4559b53353ab3714eb740980df7980df14eb0dedf3c6f3cb9df3c6f30b6df3c6f0e342e3527142527a11ef3c6f3162df331f0df07cb0114a8d04d1df1e00c01ef333d30dedf033d308d38d038c359b3d303e11df07cb0770ea03d1df1e03d3d333d37bfc6fa1e373030e5352f777c7eb17a1013d3d17bf13d3d13c6f71ccd13df7782d1df77e53df173732b7759b0b7b0f777c1eaac5b7ac7aa3d8d5e380e345fdfab45fdf0e35577aa553350e372d1df72eaac97ac7aa3d337bf7bfc4f3390f1e3250001ff0e34631efab4631ef0e35583f77aa5533c93df350e3884788bb2b82b8472988472bb0b660e80e67b6df669d660b0e61e840e6ab0e60b6364cd4ebeb44f40df7d0df47d0df7d0df47d0dfebc0f1b412f4ebf40df7d0df1c646eb46f40df61c641b45eb44bb7d0df47d0df7d0df47d0df521b474f452bb1c0e640e6d6f41e6f40df0e68c1df0e6f5f0e680e6eb41e6ab0e6c82df636fe0df221b21bcb29b8d21b20ebbcb2d4f3dbb1c1df223b0e23b26b2d73df0228c2210f3242f1c7b9b7b9bbbcb0dfbbcb0dfcb0df7b9b2cb2d4f29b2bb1b6e6fb1df6618f0e680e6eb41e6ab0e6c5f6ab6 74))) (by decide +kernel)
def ZfN : List Zi := Zl Ze 512 10 [0x606010142c0404806,0x606010940a0404806,0x606010a40a0404806,0x606158080a0404806,0x6060b8080a0404806,0x606118080a0404806,0x606038080a0404806,0x3038080a0404806,0x3003030080a0404806,0x6603030080a0404806,0x1003030080a0404806,0x4203030080a0404806,0x3080080a0404806,0x3298080a0404806,0x3100080a0404806]
set_option maxHeartbeats 0 in
lemma ZmR : Zd Zg ZfN := capStep Zac (Zk 230 708 0 (Zb Zh 692 (unW 0x897f8b1f470aa0df83cf8aa0df843f7df764f04b90f90f0e890f90fb1f4704bae0001ff4bb1f4a70aa0df4b0b1b0001ff1e84961df702b04b993df0b4b8cc8470e800a0df831f31f0a0df8470d01ef324f34b9df324f30b8df324f2e3c4f1e30b20e84702de7df324f1e38d50001ff8470e82be50df8e50df84738f1b4b0e890f472b4b46f650001ff4bfe0001ff483f72be50df4b0b991df470b45f2bcb0b4b893df0b64b8c0f447c7d7c35f97b1f0e4acf4ca0df7cca0dfca0df90f90f435af7c24f7490f0e43433b7c67f7c0e4a0ca0df41c42c1df44f2f793df57bfb3f0df8fb1c11ce2f1478d02bfb650001ff0e00f0e30d01ef6b3512df3a1f33b0e3383df0338c30b630001ff66ff02df35a3df3ef0001ff381c91e3f91478d402df2b0e900f9339324f6b390f0e3df0001ff503df333c30b9ff1df4a3df3ef0001ff3860f0b1750001ff470b0b2bb04df2b0b36af24f0b0b90f550b30b33bcd1df183df8b27f5b9f2bf1f90b0b2b50b567ce9f9cb51fb1f1cf1a9f9a9fda0df1a9fda0df1b46f1cd50001ff10d01ef55f27f1190f0f1df1a9f184fdfa23df6f1df915d413dfa7f1167fa5ff50001ff1a9fda0df1b8f9c1fcc1de1df761dfa9fda0df8e1df1c1f693df572dfc50001ff152f887c8148f147812b112f9124f88b12df11390f220001ff9115d1131385f4172b1810b12a3df10b1b50001ff498844b1f44d80df4d80dfd80df512df90f4b9df73c6f33ac90f213df344330344281df48b90f1a3df353b50001ff49880e49b1f0e4abf4abf4abf312df24f7390f90f3390f90f33503df1e3034451f4861df0a3df38b3b50001ff49881e42b42b212df24f744390f90f4cf2df440001ff0e43430e4a02b4d6f70b50b56b0f935f9778877931f31f2b78d98d24f7790f06f7fe1df38d98d5beb79a403df793a3b6f970b758b59b13f7df8847125f25f47924f8890f474391474a4743a387f18475159b721df0b1cf02b0b98821470b2bf02dfde7df30f38b05fcd3892df033d3f39da93df4b0b8b2be1f335353 93))) (by decide +kernel)
def ZfO : List Zi := Zl Ze 512 10 [0x30305c0a0404806,0x801818040504806,0x3030080a041d806,0x3030080a0449006,0x606010149e0406806,0x606010142c0406806,0x606010940a0406806,0x606010a40a0406806,0x606158080a0406806,0x6064b0080a0406806,0x606118080a0406806,0x606038080a0406806,0x610030080a0406806,0x74d030080a0406806,0x653030080a0406806]
set_option maxHeartbeats 0 in
lemma ZmS : Zd Zg ZfO := capStep Zac (Zk 230 708 0 (Zb Zh 577 (unW 0xb0f4bb0f1b0f7c4b1c4f4b31f31f1164f324f337bf0c8df8343034b1df7df0b3b0f4bb0f1b0f17c4b1c4f4b1194e3432b34b1c4f0b34b5bb0f92f7c4b85f83f4b960df960df4f0001ff4b4b34b884b34b383d0001ff4b4b47c9f4b45f1b81df3c9df4b54b5652f5b17c1a7f150f11d2f1cd5b11a5f1138811881313472b112fd60001ff10b1b0f7c50f7c5b4b17c4be80dfd2fe80dfe80dff42df390fc6f338cadf73430350f381df50f13f53b0f7c50f7c5b4b17c5b4b4b0dfd2f4b0df4b0dfe42df1e341e30350f181df50f5b0001ff3b0f50f5b4b17c50f7c950dfd2f950df4f0001ff050f350f7ce0001ff4450f39b34450fa0950dfd6f50fc61df56b0f35f5b50f4b1931f31fd2f5b0c01ef5b460001ff51f5b1b375beb45baebeb5b3a3b6f5b1b5b59bb0f17c5bf150f2e9df92e9df1125f25fd2f191c4f13c4f8c4f14a4413a387f183f432df159b1b821dfb0f7c1bf51f5b4b150f85fd2f1bf1b1b3df7df742df05f30f303d3f39d4bc71df1bfe1f3359d9d3b0f7c2b0dfe70df5b4b150f160001ffd2f2b0df440001ff0e30b3a0f32b35b4bb71df2b0df1e388478802d0df82d0df847522df33833c6f42e3173df0e380e3eb41e3ab0e30bc91df884702b3350e38fb847882b860df8860df847422df3383390f3315f33073df0e380e3eb41e3ab0e35b91df884752be1f353398f353ab3fb5f0df86b1b96b1bcb74f990f72fa7fcd8d903f6b9a1f36f00fa1f00f96b00f9a1f00f9040001ff33f2fd4f3d3a1f00f36e0001ffb10001ff61f972f6b9212dfa61dfa1f00fb93dfd02dfa31df34460001ff149b1f44f50df94abf14abf222df3324f43390f1e3283df0e3f50df0e3fb9802df414081dff50dfabf337a3df3872df0e3 80))) (by decide +kernel)
def ZfP : List Zi := Zl Ze 512 10 [0x620030080a0406806,0x3003030080a0406806,0x1003030080a0406806,0x4203030080a0406806,0x8403030080a0406806,0x8030080a0406806,0x801818040506806,0x3030080a042c806,0x3003030080a042c806,0x3030080a0438006,0x3030080a0449806,0x3030080a9702006,0x3030080ade02006,0x3030080a3402006,0x3030080a7102006]
set_option maxHeartbeats 0 in
lemma ZmT : Zd Zg ZfP := capStep Zac (Zk 230 708 0 (Zb Zh 658 (unW 0x30f1c18b50b30f52b2b30f2b12b50b0b61f140ba5ab0b2b181f10b118b52b10b13150b45f30f55158b550b98f0b5581517cd0ad62df7a08bf78bf8bf08bfa373df21b1c871b75f42aaab28bf02d7f64f7f6f5e1df2aa28bf059d676c62df5658bf65566566931df570b5a7a02b72b0b5a556c5870b545aaab52b50373162df5303553359d57755aa52b5533770ea7aa0240df7240df70ea273df0ea80eaab0ea0940001ff77cbaa008bfa3a59d5775aa5240df55a6a558fb847882b985e0df847cb3383390f1e3e90df0e380e340e3ab0e30b988470b2b3350e3414eb4409d0df49d0df14eb1b337bf3341e3f7f0e380e340e3ab0e3a52dfb8f414eb09d0df3350e3510e52bb04df2b0e53b15f3be70df0b0b55b9f2bf1faa1df52b5564b1fb54b52b480df4b480df12b5952df3e315f3318f0e380e340e3ab0e35e91df510e52b53353ab33b1b93b60f5b3bd4f3b0c01ef5bf0f93b8e0001ff3c3b78f5bfcf78f9fcf78f9410001ff3e42df3d3fcf78f33b9b1dfcc3b5bc0f9c42dff61dffcf78f542df3c0001ff38f0dfb0f2b3f17c204b12560001ff04b78f1001e30c01ef5e38d1e3224b1020272f1e352f5b14b92e9dfb0f4b9f19dfb0f94b33b4b84b472b4b4b9b18dfb0f0b4b4bb3f50f12e9df7c35f5b50f50fd2f59f50fab0df07cab0dfab0df50f33b0751f4a0ab0df50f1c50f200001ff142df7c50f57bfb7f0df4bfbc0f14b150fcb060fd2ffb1cf78f078f78f60f303f3fcf36b3038c3e32df8b1df43f2640001ff329f34b1b18df50f66f1cd2fe70dfb04dfe70df860001ff384f3b4e0001ff0bfb0001ffb2f5b9fe70dff1f5bd91dfe70df567c4b7c5bb0f7c50f7c5bf150f4b650001ff4b8b0df8b0df308df552df4b4b34b4b884b34b384b444ba04b4b1b4b9a0001ffd61df54b 82))) (by decide +kernel)
def ZfQ : List Zi := Zl Ze 512 10 [0x3030080a0e02006,0x3030080b4e02006,0x606010142c3802006,0x3030080a3802006,0x3030080a4f02006,0x3030080a2e02006,0x606118080a1602006,0x606038080a1602006,0x1003030080a1602006,0x4203030080a1602006,0x1818041902006,0x1818040b02006,0x801818040b02006,0x1818041502006,0x60603808e60502006]
set_option maxHeartbeats 0 in
lemma ZmU : Zd Zg ZfQ := capStep Zac (Zk 230 708 0 (Zb Zh 683 (unW 0x52f777c7dc2df171ac125f25f2b72e17759bbbfbbf0b7121df4f9f4eb308df440bf0bf41b750001ff4eb9c2df3c0001ff4ce1df4eb6c2df1d1df8c2df55f4d81df4eb5c2dff51dfe82df4c0001fffb1cf321dfb3f2fb1cfbcb3b1be3fa3f21b008dcb0f0f070f3c0cb3d0001ff00a5f1b64f206fbe1df23d0270f0eb2df2ab1df23b29b2df202022f6f2221df02fe3f34ff60001ffa3f7af70f70f64fcbc60001ff55ffe0001ff70fc22dfab2dfae1dffa2df4d1df70f70fdb2df1a1df8b2dfc81dfea2df471df8a2dfe51dfd82df97f421df88eb478eb82bcd81d0df847af0001ff2c0001ff865f8eb472bd9f0bda0001ff88477f70b2b0bc1f031df5060f08b7c35f550d3f1c007c05445b3f0557cf72df7c78b4a50237c05f58c1df069d0e50e1f05b40001ff2f21df221b21b1c258d2c1f20e0525c5f0e2cbb3f229a0001ff208c01b1af329f3d05fb1df269d9a3df2275fdf32d21df0b52f0b30f7c8b1b8a0001ff052bd3f2b0b5b81c10b50b585f10b470b2b092df8e1df2305f9d8a3df30f0b50b568b2be1f10bc21df52a3f28b00205575f78b4458bf25451fa550742df8b7a11ef5309d551d0001ff26552737df351b331dfcc1b01b081f0c5f0c5fc5f0010f2340dff0f821b9a0001ff42a0ab2c5f02a5fa5f2f6f7e1df23d02c5f01b6782df60fbf60652662660b0b1e52b2b0b2b0b1e5340df5850b545a5ab52b5282df30b3532b355335ca1df5e52b5533b0f0b5b7c03f50b5ec4df2b5b0b340df2b2b580b66f5b4cda5ab2b340df5bcbcb5b0b91b52b340dfc5fb72df35b555b50b55af552b5565b503facf5b0f7cec4df2b1e50b0e52b30f0b55d3f2b205f2359d552b59d9d6e1fd51df58b31ef8b31ef30f108b0102b02b1000b2972df1810b142a1ab22b12df7df110b12df7df12df7df10b630f30f608b6065286266631df530fcb0b1e52b2b30f2b0b1e561f5850b545a5ab52b5772df330f3532b3553355ba1df0e50b4e52b0e533 90))) (by decide +kernel)
def ZcX : List Zi := Zl Ze 512 10 [0x303008e60502006,0x606038084a0502006,0x3038084a0502006,0x1003030084a0502006,0x303008b80502006,0x30300a9e0502006,0x6062a008520502006,0x60603808520502006,0x100303008520502006,0x2101818520502006,0x303008b00502006,0x303008720502006,0x100303008720502006,0x303008fe0502006,0x303200040502006]
set_option maxHeartbeats 0 in
lemma Zjx : Zd Zg ZcX := capStep Zac (Zk 230 708 0 (Zb Zh 696 (unW 0x71b0e46c44747744872b2b72b4ab42b447c0f1c4f70e434472b159b470e48447759b59b8fb84aa0e840ea1e82b98ac8aa31f31fab0eabe2df988aa4a3a2bac5588aa4a6a1e5101df071b01b12f51f2008d08d16f8d037f02e0001ff1e08c04af0112df23d23d3d3059b202c41df776e2df1eaf7f0ea80ea0ac7ac7aaab0ea0332df77ccaaf80dfa3a0055770ea5a6a1e5771baa7aaf5f0ea80ea2bac7ac70ea31f31fab0ea0e2df232df770ead03dfa3a2bac5ea1df5775aa5a6a5ac0e57eb4ad9df735f5b47a4ebebec6df3b35f5b75d0df931fac5d0dfa4eb057df3b35f5b79ed2dfaac5d0df4ebeb9811ef535f5b78b973df5a5690df55affb001df7fbcb98dc1f4a057df3b06b46fb6ffbbf0001ff16f8d16f16f31f31f8c16f0c01ef5b132df93d23d3d316f59b1811ef8d6f2df2b41df52f7735f5b77eb5b7a8877887a7a9b6f5b31f31f2b7cd9050001ff5b36f7759b0b7b0f8d16f8deb7735f92f0ea7aacb6fac31f31f0a8d5b71eaac0e5a588aa0e840ea1e80ac8ac8aaab0ea01884aa4a3a015588aa4a6a1e58fb8aa0e840ea1e82bac8ac80ea25f25fab0ea8d2df032df88aa4a3a2bac550e84aa4a6a53c9df1e5fbef0df8fbcb11b1b14a8d5bf6b0424acca3b8d37f8d87ffb730001ff0edaf25f25f8cdaf91c4f93d23d3d3daf59b83f3f2df2a41df7c479911efb20001ff4472d9df34f447eb5c0001ff447ac9acfc0df14725f4fc0df71b1d2df1c4f114742d1df7ac18b983f8b147f9f478bfc0df8b152f887c5bf88447a4477447a7a8187f125f25f47180e1478159b47b0f777c1eaac5b7ac7aa25f25fab0ea8d940001ff177aa303dfa3aac15583f77aabbfbbf5a6a1e5 77))) (by decide +kernel)
def ZcY : List Zi := Zl Ze 512 10 [0x303174040502006,0x3031d0040502006,0x303188040502006,0x606038ac040502006,0x1003030ac040502006,0x303204040502006,0x303540040502006,0x30311c040502006,0x303150040502006,0x6060388c040502006,0x30030308c040502006,0x10030308c040502006,0x6240301c040502006,0x63d0301c040502006,0x60f0301c040502006]
set_option maxHeartbeats 0 in
lemma Zjy : Zd Zg ZcY := capStep Zac (Zk 230 708 0 (Zb Zh 711 (unW 0x7c47c852f4785af447c47c5b47d4407f174900001ff4b5fb5f0b5f4b5fa13df4151f07c0001ff414cb465f48b7b4971df8b31ef8b31effcfc1852f55f18300001ff117c471193df1012b31f31f1100e177f111e1df113d10b1acf3cf110b852f0b0b80b817c478bf0fce0001ff8b50b1e2b913df0b11f1df853df59f5b0b1881df10bbbf2b0b401df271b21bcc424f80df0e21b81f22a5f477f2a8d020e0001ff20e08c004af3512df0dedf03052e278b4541c5b2f3b803df0b8b4a8b5b70dfb04dfb70dfb9fb70df55390fc6f55f1f1b1df5565b70df52f477c47c5b81c2e4f60001ff147c2e4a290df0290df4290df290dfe03df90f90fce0001ff23c6f714524481df47c0f10f2eb92f871bef2df0a7a42aa0f80df7f80dfacab2f80df00a251fb7f706ffe1df2aa2f80df0527255625a525f41df2b0f45b84a7f5b44eb1e4aeb190df5b4190df9ab190df190df5b4eb1b1c5b49f80df6c35b4eb190df190df1b5b4958f0001ff65b4eb190df190dff82df141df70e4cb4870e4a47a448a0dc0df7dc0df4ab4dc0df44a2170e4aa215270e4644a525171c0e461f4473f7df4477eb0e487ac97090df4ab4090df447103df1470e43447ac18b42f470e464478b42f8b1301df071b01b1b424cb09b08d60f8d02c0001ff424a08d02e0001ff1e08c04af0bb0001ff27d1df0323d056d6f02e41df52f4745b81b2e4d4f147c47c1e4a2b02b42b8f2df55f08d1df4144bbfbbf56d6f70b70b55eb5870b5973df5a7a45aa2b2b72b0bab52b55a6f2df532df70b55355a2b2b5fa1df5bbf755aa52b557dedf5b0f45b8413f9b35feb44544ebeb44a5ec4df2b5b4a50df2bab2ba50df9b458d260001ff5b492afcb39b452ba50df559b49b5569b4eb559b59bdc31efdc31ef71b0e46c4870e4a7a448a2b2b72b4ab42b44a3f2df432df70e4344a2b2bbbf5570e4aa53c9df1e5 86))) (by decide +kernel)
def ZcZ : List Zi := Zl Ze 512 10 [0x30030301c040502006,0x10030301c040502006,0x42030301c040502006,0x80301c040502006,0x30801c040502006,0x420181c040502006,0x303208040502006,0x303030040502006,0x100303030040502006,0x1830040502006,0x801830040502006,0x3030d4040502006,0x18d4040502006,0x317818040502006,0x312018040502006]
set_option maxHeartbeats 0 in
lemma Zjz : Zd Zg ZcZ := capStep Zac (Zk 230 708 0 (Zb Zh 730 (unW 0x55850b0b850b0e545a5583f52b2bab52b50b2b0b55953dfc7f55350bcc0001ff0b552b2b52b1df550b5bbf0e52b1e54e87c47eb8b0001ff44a7883f8ec4df2b5bab2b270df5b8270df8471ba7f5b72f553df35b8df1df8472b270df555b5565b884752b9d5641df43cf4ebeb44ad0dfed0df4ed0dfed0df4ebf43df8d0001ff43e1df4ebad0dfed0dfe43dfa5f4a81df4ebad0dfed0df392df541df47a40001ff0e484475bf44747eb0e487ac947ed0df4ab4ed0df447d43df147ce0001ff0e43447ac18b42f47f81df0e464478b42f8b1fbc01df3b1bacf3e0001ff27d008dbd2dfe83df065f14f2fb6e0001ff5d005d3c05d5d0051f1b2af238faf1df23d025d0543df2eb1df23b2c33df202022351df2d9facfce0001ffad2dfcc0001ff3f0001ffec2df14f5d14f5d5d14f5d5d832dff33df9f1df013df6d1df14f5d343df5a1dfb33df981dfaf2df771df14f5d292dfbb0001fffba01df3b0001ff26b3b1bb50001ff13bfcfc17d0001fff2f8d04d2df81fc83df0a5f14ffb5b2df5d5d05d8c5d91238f9af1df200f933d5d833dfdb1df260001ff2c53df2251df4b0001ff6bb50001ff1e90df98174f9fe0001ff6b3d2df1eb5d0001ff4d4fa114f914f6b5d1ab14f5d114f5d5d1043df19f1df10b0df131d8f114f123f9d33df6be81df1558f619f2df671df14f5d192df10b0b10b0b818b50b5540ba52b2b0b2b1ab0b2b12b5033df118f1df10b1318b52b150b55155810e50b518ae2df82d9df452f7a83df4783e0df8ec8df3b52f5b2b3e0df5b478c52df884fdf3b52f5b923df5b472b3e0df0e8b08df3b52f5b0b5b470b2b0b341df0e87c4787d2df81e0001ff483f72bcbf8cbf82bcbfcbf471b723df34f8322df8623df60f5b0001ff472bcbf0b75f0b6681df470b45f2b8a3df0b19fcd801df86b66f17c3c0001ff02f6b2d2df1ee0001ffbaf8d153f3b2dffc6bfc153ffc153ffc11c2af51f110e1df31b60001ff3d153ffc1323dfcb1dff2f6b146f18f2df571df53ffc092df151df1829f442d9df4735f5b72e4a4320001ff4bd0dfac7cbd0df0bd0dfbd0df41423df7c67f034f460f44c1df8b7c457b4fb701df8fb66f184fdf3b6b47bc0001ff81f1d2dfb3f783df0d7f2bfb2e0001fffc53ffcfc8cfc8b0001ff5b14a0001ff927f2f6f5b33dfc0bbb1df023df3a1dfacf953df2051df83b81b08df3b0b478b8bb3f6e0001ff8b50b2bb04df2bb9f2b0b1023df3f1df163dfcd1dff1f5b0b0b562b 112))) (by decide +kernel)
def Zda : List Zi := Zl Ze 512 10 [0x100308018040502006,0x333818040502006,0x31e818040502006,0x100329818040502006,0x320018040502006,0x100310018040502006,0x3101818040502006,0x2701818040502006,0x15101818040502006,0x101801818040502006,0x421801818040502006,0x5001818040502006,0x3301818040502006,0x880801818040502006,0x420801818040502006]
set_option maxHeartbeats 0 in
lemma ZjA : Zd Zg Zda := capStep Zac (Zk 230 708 0 (Zb Zh 789 (unW 0x611df0442f7f0e0cb092f7c1f055fc7f464f0a057df3b008ce2f0e04e0001ff2e0219f033b059f3d002f0001ff0257b03f0001ff250001ff2511df22cb260f2c1f255f4af206f20258d8cc0f202eb2df20e03b28cf3d01c1df229d2283b5d97f5d93b84fdf81f02f943ba93b8d96b9ab3be90df93be90df96be90df93ce90df10f3b333b336b384f33c353b693b96b9cf2df871df3ce90df592df3fb021df87fb1cfb03f7cc7f0001ff40aa0aa7aab0fb7a2dff7f00f7f3c7f7fac0a10f03303373030355672f57a1df78b5a5f7f53445f5f3b53bde0001ff3b8b78b8b465f5a9811ef558bb9fee0001ff3b3c50e3c53bcb551f6f0001ff5bc1df3b67bedf3b553c411df3b52518f0e3bb3f3b92f3b02f6af3b5037f1811efb9f4e0001ff3b69f8c0e69f21c3b384f3b4a0001ff8cf3d69f5baf3b693fdf3b269f951df83b0b0b3b0b0b43ba0b3bb18df8b0b0bab3b2b0b3bb18df2b0b2b0b2b2b0b3b30b3bb18df90b0b8b8b2b2b53b863b660b60b60b60b687fb02f71c700001ff43baa3baab7f7aab3bf5ff5f3bf5ff5f71ef5fa373df3b367f3bcb5af72b0001ffb2faf5ff5f55eb51f6657bedf3b1df667659f565f5f65683bfbf2f3b1c58f43bacb3b1811efdd2df863df5d2dfab3bf18f18f3bf18f18f3bf18f18f3bf18f10f3b333b331d0001ff3430001ff33bf353b663b662e0001ff6baf63bf6492df3211df08281b0e01b37f08243df06b6b404a08d5bf6b0051f0e08c29f0e0308dfd9f4b2cc03122df6b003d057b075f0237f751df4e835feb447ebeb44a78eb82b5bab2b4d0df5b84d0df8471b61f5b60f463df35b8302df8472b4d0df0b5b50b65b88470b2b0b77f111df28280b0df2121b2af18043df211478d20c4f26e0001ff2008c31f31f00452df30d01ef6b33d02e28b31ef8b31ef10f2816b1815d3e0001ff5d10cd2df42a10c4f100b0dfab231f31f0b0df100b0df10028b0001ff110d01ef65f202df123d120b0df1163df252616b102022651df14e87c4744a78c4f82b5bab2b1b0df181b0df8471bf53df10b0df1318102df8472b10b5b50b6188470b2b0b1fb011df828fbcc6b3b1b65f6b8fb84f6b1bfc0001ff6b478d038f83fc9ffbbaffaffaf8cfaffaf36f4b2cc6b338f6b002df3dfaf5645f6b23c9df9a3dffe0001ff 105))) (by decide +kernel)
def Zdb : List Zi := Zl Ze 512 10 [0x960801818040502006,0x840801818040502006,0x1320801818040502006,0x4401818040502006,0xe201818040502006,0x18187c0502006,0x18186c0502006,0x18182e0502006,0x3078180e0502006,0x183c0c0502006,0x3030080a0e02026,0x1818040507012,0x30801804050b012]
set_option maxHeartbeats 0 in
lemma ZjB : Zd Zg Zdb := capStep Zac (Zk 230 708 0 (Zb Zh 508 (unW 0x559d54bfb30f3e51511ef52b2b52b54b2b30f2e598f1e545f30f2e53c9df5f2f4b5e1f5354ba93df4b552b05f4b831df30f1b61f7d530f52b98f30f98f2b2b5543f50b0e52bcc330f31a3df32b353731df4bfb16c8b1b4b12b98f4b98f12b8b0b9cd4b10b8b0b2b74f3324f30f3390f3e3cd0e392fc1f1e32b0e34eb4b5f4eb44bfb5f4ebeb4b5fb5f393df8b0001ff4eb41ba02df4bfb5f293df67f4ebeb4191df4bfb5fa92df841df7c45b52fc0f0e4483df44bf5b44a2dfb5f4b5f14bf4bfb5f11b783df1414902df1193df1fd1df14bf1683df5b4cb391df13f41f0f583df781df14bfb5f992df14cd4eb44f50dfabf4abfabf4ebcb34343f50df3183df67f4091df4ebf50dfabf892df346c4eb449bf9bf49bf9bf4ebc73df19f4502df4eb9bf9bfb73df6464eb69bf6792df64cd4eb44a6f6bfa6f6bf6bfa6f6bf1b34343a6f3673df64646a6f6692df387eb0e472d9dfb23df1e48a4aa47aab4ec0df43b2e9df97ec0df44a44343b2e9df9744aacec0df4464542f744a542f542f6e0df5853e0001ff50b53b0b4506f5a2e5ab53c2df52b50b04df2b02b0b552e32df20b55205f059d3e52b1e5911df2ef0001ff26b6b20478d8c7d2022c2df20e03b26b3d02e2811df3b882e90df3b3b8dd0001ff3b6b84fdf3b6b007f478d8c3c3b4e0001ff3b0e3c2d52df3b33b4b6b3d3c3b23b42f4c0001ff711df221b27d4c1f255fc7f64f208d08ce2f2020c2df21e03b259f3d02dc1df3e2 68))) (by decide +kernel)
set_option maxRecDepth 16384 in
def Zpv : List Zi := (((ZfH ++ (ZfI ++ ZfJ)) ++ ((ZfK ++ ZfL) ++ (ZfM ++ ZfN))) ++ (((ZfO ++ ZfP) ++ (ZfQ ++ ZcX)) ++ ((ZcY ++ ZcZ) ++ (Zda ++ Zdb))))
set_option maxRecDepth 16384 in
lemma Zjq : Zd Zg Zpv := (Za (Za (Za ZmL (Za ZmM ZmN)) (Za (Za ZmO ZmP) (Za ZmQ ZmR))) (Za (Za (Za ZmS ZmT) (Za ZmU Zjx)) (Za (Za Zjy Zjz) (Za ZjA ZjB))))
def ZfR : List Zi := Zl Ze 512 11 [0x3030080a0400852,0x3030080a0400846,0x3030080a04008de,0x3030080a040084a,0x3030080a0428806,0x3030080a0404806,0x3030080a0406806,0x3030080a1602006,0x3030084a0502006,0x303008520502006,0x3030ac040502006,0x30308c040502006,0x30301c040502006,0x308018040502006,0x329818040502006]
set_option maxHeartbeats 0 in
lemma ZmV : Zd Zg ZfR := capStep Zjq (Zk 230 223 0 (Zb Zh 793 (unW 0x889a0001ff0e84788ebf88b6fdf82bfa0dfab8decdfdecdffa0df88fa0df847fc0001ff02f7c5df806f847d5df72bfa0df0b02f88b7f0e8470b2b0b6f0df887d8875f84788750001ff88cafdf8c9fc9fab8c9f88c9f847ec0001ffe2f8860f8806f847c9fc9f502fec7df8711df8475ed7dfc9f4c1df55f0df5e5df1c8805f65f60f81bc30001ff1bf6feb64f1b85fcbffd0df8fd0dffd0dfabcbffd0dffd0dfcbffd0dfcb5afa3f81bb10001ffa3fad0001ff1b920001ff8cfe10001ffcbffd0df5f0001ff700001ffe91df8411df03f791df1b100001ffe81df410001ffcbffd0df471df3f0df4cbeb4cbeb8423f44ebeb44820dfa80df4a80dfa80dfab4a80dfeb4a80dfeb19f34f4fc3dfe2f7c3dfeb620001ffeb820dfa80df1f0001ff03f460feb4b10001ffebeb4eb820dfa80df371df2f0df4cbeb4cbeb8412f4eb4544420df750df4750df2bab4750dfeb458b0001ff34f492feb465febeb45420df750df567f40bc45dfeb97f552b51f0df5f5df76c5e3df7debeb7a8743fab6fb6f7b6fb6febadecdfdecdfabb6fb6fab5fdf36f34f7f20001ffeba03fbc0001ff84fab6fb6f5410001ff78b5ad81df5a3fa5b6f5fe0df81b140001ff4ab55df8eb86af4cda87f87f887f87f4adf01efdf01efab487fa07f34fb6fdf8030001ff4abd0001ff484fa87f87f5510001ffcafdf88b4ab81df4a3fa587f560f1b8e0df0b6cb30001ff50b526f430df26f430df2b26f5bc0001ff51b1c851c0beb548f5ab5430df2b46f34f0bd40001ff4d0001ff526f802df430df5455dff11df4c1df50b5c1f55430df2b702dfcb03fb00001ff5f5df81f13f05ff0f43f7d66f1bf3b0df1bf3b0df3b0df1bf3b0df1b1c1ccc3cd31bf3875f660001ff3eb46fd8f3ab1bf3b0df32c0001ff240001ff9c0001ffb30001ff1d0001ff230001ff1bf3b0dfe8f375fbaf520001ff381b12f7d48fc1f866f98f790df8790df790df98f790dfc0fcd37c5df881f8fc3df010001ff398f3ce0001fff0fe31df30f0001ffebf0f72f7af3ab98f790df30af050001ffbb0001ff8acfc7f540001ff98f790df041df31b5d0001ff36f4d0001ff330001ff376ceba7aac680df7680dfacebaabfdffb37d5df737c3dfeb700001ffebac3bf0001ffcb1b387d7f3abac680df35130001ff78b5a5680df53a61df5d30001ff381f13ff0f43f7db8fc5f370dfc5f370df370dfc5f370df72fb8fb3f43f7db60001ffc5f370df522dfcbcc1ccc62af560001ff6c5f6455df13f6884f011df6eb1dfebc1f38f010001ff6abc5f370df64d0001ff2b0001ffd8f686c1b8b88b2bb50df8b50df2b2b8b1c1b86c61f8b2bb50df0b6ec7df834f80b301df60b60b61b1df0bf2f6eb0b310001ff6ab0bb50df6e61df0be8f6761febacb7a700df940df7940df940df700df940dfacc1b71beba700df940df51b6743f6c45dfeb6c5700df940df6d01df560b1df92f1b687610001ff60c11efab0c11ef700df940df64e0001ff64f7af67d43fb3f43f7df60001ff4eab60fcc3cc313f3bc2dfababcc6cc666f6abab702dfcb03fde0dffa1dfb3f43f387dbe0df3db1dfebc1fc0fcc31eab 143))) (by decide +kernel)
def ZfS : List Zi := Zl Ze 512 11 [0x310018040502006,0x1801818040502006,0x801818040502006,0x2101818040502006,0x4201818040502006]
set_option maxHeartbeats 0 in
lemma ZmW : Zd Zg ZfS := capStep Zjq (Zk 230 223 0 (Zb Zh 277 (unW 0x5e5df84f1e846f845f5df788ab84e0df82b5f5df4e0df84e0df84788f20001ff87d0001ff5f5dfda0001ff88472b4e0df8881f80b1b0001ff88470b2b0bcf0df841beb7d4405f51f5e3dff0f0eeb44ab4a3feb0bfeb330df05f0bf40bf0bf40bfebeb4030001ffeb6d0001ff05f84f451f4eb330df0bfeb41beb000001ffeb3b1df84f4020001ffeb4eb330df0bfbf0001ff55ffb7e0df851ffb1cfb960001ffa5fcbe8feb1b0001fffb150001ff3b0001ffb5fdf650001ff09f92fab10ffb55f70f70f10f70f70f10f70f70f10f70f1b1c430001ff8cfc0f430001ff8cfabfdfa31df10f70f70f60f6b1dffb000001ff2b1df200001ff9a1df600001fff81df510001ff10f70f6f0001ff60faf0df85c0f0b0b34feb56cf543f50b5ab5a70df2b720df622dfa70df0ba70df2b720df56d0001ff5fb430001ff3d0001ff51f0b330001ff5e0001ff5720dfa70df522dfcbcc1b0001ff50b0e5a70df2b59f0df8877f0e8eb47b55df8eb8e20df1d0dfab8940001ff81d0df881d0df84e16df729fb3f88cc8806f8eb47e20df1d0df0bf2f881b8c1f0e8455f70b2b0b03f 52))) (by decide +kernel)
set_option maxRecDepth 16384 in
def Zpw : List Zi := (ZfR ++ ZfS)
set_option maxRecDepth 16384 in
lemma Zpx : Zd Zg Zpw := (Za ZmV ZmW)
def Zpy : List Zi := [([0, 1, 2, 3, 4, 5].map xN, 10, 2)]
set_option maxHeartbeats 0 in
lemma Zpz : Zd Zg Zpy := capStep Zpx (Zk 230 20 0 (Zb Zh 31 (unW 0x92f23f7d23f92f74fab640dfab640df640dfab640dff0f43f7d23f92f48fab640dfc1fd4ff0f43f7d23fab640df92f93f 7))) (by decide +kernel)
lemma ZpA : Zd Zg [([0, 1, 2, 3, 4, 5].map xN, 10, 2)] := Zpz

def T_raw : Nat := 15046614316263625011
def wit : Circuit := ⟨[⟨.or, [1,5]⟩, ⟨.and, [1,4]⟩, ⟨.and, [4,5]⟩, ⟨.not, [7]⟩, ⟨.and, [3,9]⟩, ⟨.or, [8,10]⟩, ⟨.and, [11,9]⟩, ⟨.and, [12,0]⟩, ⟨.and, [11,2]⟩, ⟨.not, [14]⟩, ⟨.and, [15,6]⟩, ⟨.or, [16,13]⟩, ⟨.not, [17]⟩], 18⟩
lemma wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
lemma wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := Zju wit_legal (by decide +kernel)
lemma upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
lemma lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact Zdp (T := T_raw) (Tp := stop_T) (V := 13) (Lf := 10) (p0 := 0) (p1 := 2) (p2 := 14) (p3 := 15) (by decide +kernel) (by decide +kernel) stop_B (by change ZP true stop_R stop_T 10; exact stop_L) (by decide) ZpA h hlt

end PEqualNP.Outside.V_meta_127475__k13_aux

theorem PEqualNP.Outside.V_meta_127475__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15046614316263625011 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15046614316263625011 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127475__k13_aux.upper, PEqualNP.Outside.V_meta_127475__k13_aux.lower⟩
