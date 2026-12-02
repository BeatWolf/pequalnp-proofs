import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127910__k14_aux
/- SPDX-License-Identifier: Apache-2.0
   Checker and bridge adapted from open-goat/pequalnp-proofs pull request #141322
   (V_meta_126997__k12.lean) by MiguelTorresPerez, as used in the merged V_meta_127264__k13.lean
   (odinfree). Namespace and row payload changed. Counted-NOT split (ZG, Zdi, Zem) added. -/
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
def Zct (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
lemma Zac {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
lemma Ziv {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (Zct d) b a := by
  rcases Zac h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, Zct, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
lemma ZnA {u d} (h : allowed u d) : allowed u (Zct d) ∧ Zct (Zct d) = d := by
  rcases Zac h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def ZX (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ ZX u target k (insert (bin d a b) U)
lemma ZX.stop {u} {target : Sig} (hp : proper target) : ZX u target 0 {target} := ⟨rfl, hp⟩
lemma ZX.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : ZX u target k (insert (bin d a b) U)) :
    ZX u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
lemma ZX.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), ZX u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (ZX.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : ZX u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (ZX.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : ZX u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma ZdK {u target k S} (h : ZX u target k S) : ∀ a ∈ S, proper a := by
  induction h using ZX.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma ZnB {u target k S} (h : ZX u target k S) : S.card ≤ k + 1 := by
  induction h using ZX.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma Zar (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma ZaE (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma Zak (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma Zaw (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
lemma Zao {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
lemma ZbS (a : Sig) : nrm false a = a := rfl
lemma ZrB (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, Zak, Bool.not_true]
lemma ZnC {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
lemma Ziw (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
lemma ZjZ (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, Zak, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, Ziw]
lemma Zcz {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
lemma Zkp {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact Zcz h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
lemma ZaT (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
lemma ZnD (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply Zao
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, ZaT, ha, hb, Zaw, Zak, Bool.and_true, Bool.and_false,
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
private lemma Zix (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Zao <;> intro i <;>
    simp only [Zaw, Zar, ZaE, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma Zpe : neg zero = one ∧ neg one = zero := by decide
private lemma ZcQ {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma Zka {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := Zix a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := Zix b
  by_cases he : a = b
  · subst b
    left
    rcases Zac hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases ZcQ ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases Zac hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases Zac hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases ZcQ hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases Zac hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases Zac hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
lemma ZdL (a : Sig) : nrm true a ≠ one := by
  intro h
  have := ZrB a
  rw [h, ZaE] at this
  exact Bool.noConfusion this
lemma Zha {u w a b} (d : Bool) (ha : ZaK u w a) (hb : ZaK u w b) :
    ZaK u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := Zka (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold ZaK
    simp only [ZbS] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := ZnD d a b
    unfold ZaK
    rw [eq]
    exact Zka e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨ZdL a, ZdL b⟩)
lemma ZaV {u w} {v : Sig} (h : v = zero ∨ v = one) : ZaK u w v := by
  refine Or.inr fun hp => ?_
  have := Zkp hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma Zdj {u} (w : List Sig) (i : Nat) : ZaK u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact ZaV (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
lemma Zpf {w a} (h : ZaK true w a) : ZaK true w (neg a) := by
  unfold ZaK
  rwa [ZjZ]
def ZJ (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma Zpg (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ZJ g = false) :
    ZaK u (w.map (nrm u)) (gv w g) ∨ (ZJ g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : ZaK u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply Zao
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, ZaT, ZaE, Bool.and_true]; simp only [ite_true, ZaT, Zar, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (ZaV (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (Zdj w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact Zha d (Zdj w i) (Zdj w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact ZaV (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, Zpe]))
    | cons i l => exact Zpf (Zdj w i)
private lemma ZnE {u target} {w : List Sig} {z : Sig} {k S c} (h : ZX u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ ZX u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := ZdK h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : ZX u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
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
        exact ⟨_, _, Nat.le_refl _, ZX.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma ZnF (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (Zar _).symm
  | some a => rfl
private lemma ZrC (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, ZnF]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact ZaE _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [ZaT]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact Zar _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [ZaT]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [Zak, Zar]
    | cons a l => exact Zak _ _
private lemma Ziy (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, ZrC i g w (hg g (List.mem_cons_self ..))]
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
def Zk {R} (u : Bool) (pool : List (Zw R)) (v : Zw R) : Prop :=
  v ∈ pool ∨ Zz v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Zw R)) := ∀ a ∈ xs, Zk u pool a
def ZF {R} (u : Bool) (roots : List (Zw R)) : Nat → List (Zw R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Zw R)) (a b : Zw R), ZF u roots p bank ∧ Zk u bank a ∧
      Zk u bank b ∧ c = combine op a b :: bank
lemma ZF.start {R u} {roots : List (Zw R)} : ZF u roots 0 roots := rfl
lemma ZF.two {R u} {roots : List (Zw R)} {p bank a b} (op : Bool) (h : ZF u roots p bank)
    (ha : Zk u bank a) (hb : Zk u bank b) : ZF u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
lemma ZF.ind {R u} {roots : List (Zw R)} {motive : ∀ p bank, ZF u roots p bank → Prop}
    (start : motive 0 roots ZF.start)
    (two : ∀ {p bank a b} (op : Bool) (h : ZF u roots p bank) (ha : Zk u bank a)
      (hb : Zk u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (ZF.two op h ha hb))
    {p bank} (h : ZF u roots p bank) : motive p bank h := by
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
lemma Zbq {R} (a : Zw R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
lemma Zhb {R} (a : Zw R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
lemma Zaz {R} {a : Zw R} (h : Zz a) : Zz (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
lemma ZaR {R} (a : Zw R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
lemma Zee {R} (a : Zw R) : cost (inv a) = cost a := by
  have : Zz (inv a) ↔ Zz a := ⟨fun h => ZaR a ▸ Zaz h, Zaz⟩
  by_cases h : Zz a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Zz (inv a) from fun x => h (this.mp x), ite_false]
lemma ZaU {R u} {bank : List (Zw R)} {a} (hu : u = true) (h : Zk u bank a) : Zk u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (ZaR a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (Zaz h))
  · exact Or.inl h
lemma ZhI {R} {a b : Zw R} (op) (h : Zz a) (g : Zz b) : Zz (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
lemma ZhJ {R u} (op) {a b : Zw R} {bank}
    (h : Zz a ∨ Zz b) (ha : Zk u bank a) (hb : Zk u bank b) : Zk u bank (combine op a b) := by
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
lemma ZaF {R u} {bank v} (w : Zw R) (h : Zk u bank v) : Zk u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
lemma Zkq {R u} (roots : List (Zw R)) {p bank a b} (op) (hp : ZF u roots p bank)
    (ha : Zk u bank a) (hb : Zk u bank b) :
    ∃ q next, ZF u roots q next ∧ Zk u next (combine op a b) ∧
      (∀ v, Zk u bank v → Zk u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Zz a ∨ Zz b
  · refine ⟨p, bank, hp, ZhJ op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Zz a <;> by_cases cb : Zz b
    · simp only [cost, ca, cb, ZhI op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Zz a := fun h => c (Or.inl h)
    have cb : ¬Zz b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, ZF.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => ZaF _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
lemma Zen {R u} {bank : List (Zw R)} {d a b} (hd : allowed u d) (ha : Zk u bank a) (hb : Zk u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Zk u bank x ∧ Zk u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases Zac hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, ZaU hu hb, rfl, Zee b⟩
  · exact ⟨false, inv a, b, rfl, ZaU hu ha, hb, Zee a, rfl⟩
lemma ZdM {R u} (roots : List (Zw R)) {p bank a b} (d) (hd : allowed u d) (hp : ZF u roots p bank)
    (ha : Zk u bank a) (hb : Zk u bank b) :
    ∃ q next, ZF u roots q next ∧ Zk u next (comb d a b) ∧
      (∀ v, Zk u bank v → Zk u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := Zen hd ha hb
  rw [e, ← cx, ← cy]
  exact Zkq roots op hp hx hy
lemma ZaA {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
lemma contraction {R u} {goal : Zw R} (nc : ¬Zz goal) {s ws}
    (h : Run u goal s ws) (roots : List (Zw R)) {p bank}
    (hp : ZF u roots p bank) (hs : supply u bank ws) :
    ∃ q next, ZF u roots q next ∧ Zk u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := ZdM roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases ZaA hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (ZaA hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := Zhb a (kept kb b rest) ka
    have hlen' := Zhb b rest kb
    rw [Zbq] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [Zbq, Zbq]
    omega
def observe (a : Sig) : Zw Row := fun r => bit r a
def table (f : Zw Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
lemma ZaB (f : Zw Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
lemma Zbt (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact ZaB (observe v) ⟨j, hj⟩
lemma ZhK (f : Zw Row) : observe (table f) = f := by funext r; exact ZaB f r
lemma Zkb (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact Zak _ _
lemma ZfU (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, Zaw, comb]; split_ifs <;> rfl
lemma ZcA {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
lemma ZaG {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
lemma ZaS (k : Bool) (a : Sig) (l : List Sig) :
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
lemma Zph {u} {T : Sig} {k S} (h : ZX u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using ZX.ind generalizing v with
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
    have bm := ZaG kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := ZaG ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [ZaS, ZaS, er]
      exact ZaL a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, ZcA, ZcA, ZfU] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
lemma ZnG (f : Zw Row) : table (inv f) = neg (table f) := by
  rw [← Zbt (neg (table f)), Zkb, ZhK]
lemma Zjw (d : Bool) (f g : Zw Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply Zao; intro r; rw [ZaB, ZaT, ZaB, ZaB]; cases d <;> rfl
lemma Zbu {u} {bank : List (Zw Row)} {a} (h : Zk u bank a) :
    ZaK u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply ZaV
    cases b
    · exact Or.inl (Zao fun i => (ZaB _ i).trans (Zar i).symm)
    · exact Or.inr (Zao fun i => (ZaB _ i).trans (ZaE i).symm)
  · have := ZnG a
    refine Or.inl ?_
    rw [← ZjZ, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
lemma ZfV {u} {roots : List (Zw Row)} {p bank}
    (h : ZF u roots p bank) {T k S} (run : ZX u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ ZX u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using ZF.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, Zjw] at sub
    have rep := Zha d (Zbu ha) (Zbu hb)
    obtain ⟨k', S', hk, run', sub'⟩ := ZnE (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def Zah (a : Sig) : Bool := !(bit 0 a)
lemma ZrD {u} {w : List Sig} (h : w.all Zah = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact ZnC (by have hw := List.all_eq_true.mp h a ha; simp only [Zah, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
lemma Zkr {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : Zah T = true) (nR : roots.all Zah = true)
    (h : ZF u (roots.map observe) p bank) (hit : Zk u bank (observe T)) :
    ∃ k S, k ≤ p ∧ ZX u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := Zbu hit
  rw [Zbt] at hm
  unfold ZaK at hm
  rw [ZnC (by simp only [Zah, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := ZfV h (ZX.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, Zbt, List.map_id']
  rw [e, ZrD nR] at hs
  exact hs
lemma Zbd {u T k S} (h : ZX u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using ZX.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [Zaw, Zaw, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
lemma Ziz {u T k S} (h : ZX u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := Zbd h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
lemma ZcR {u T k S} (h : ZX u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using ZX.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [Zaw] at hp hn
      subst none
      rcases Zac hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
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
def ZqM (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, ZF u (roots.map observe) p bank → Zk u bank (observe T) → L ≤ p
def ZB (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬ZX u T k S
def ZcT (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
lemma Zef {u roots T L} (hp : proper T) (nT : Zah T = true) (nR : roots.all Zah = true)
    (essential : ∀ a ∈ roots, ZcT T roots a)
    (noRun : ZB u T L roots.toFinset) : ZqM u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := Zkr hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact Ziz run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
lemma Zbe {v : Sig} (hv : proper v) : ¬Zz (observe v) := by
  rintro ⟨b, h⟩
  have hr : ZaK false [] v := by
    apply ZaV
    cases b
    · exact Or.inl (Zao fun i => (congrFun h i).trans (Zar i).symm)
    · exact Or.inr (Zao fun i => (congrFun h i).trans (ZaE i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
lemma ZnH (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
lemma Zks (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def ZcU (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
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
lemma ZT (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
lemma Zam (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
lemma ZaW (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
lemma nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
lemma ZaO (w p : Nat) : ZcU w (Nat.pow 2 p) = w.testBit p := by
  unfold ZcU
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [ZT, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [ZT, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
lemma ZfW (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply Zao; intro r; rw [Zaw, ZC, ZC, ZC]
  by_cases h0 : o = 0
  · subst h0; exact ZT a b _
  by_cases h1 : o = 1
  · subst h1; exact Zam a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [ZaW, ZT]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [ZaW, ZT]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
lemma Zpi (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
lemma ZnI : W full = one := by
  apply Zao; intro r; rw [ZC, ZaE]; revert r; decide +kernel
lemma Zdk {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def Zai (R : List Nat) : List Sig := R.map fun i => W (xN i)
def ZN (u : Bool) (R : List Nat) (T L : Nat) : Prop := ZqM u (Zai R) (W T) L
def Zu (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (Zai R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev Zzg (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ Zah (W T) = true ∧ (Zai R).Nodup ∧ (Zai R).all Zah = true ∧
  (∀ a ∈ Zai R, ZcT (W T) (Zai R) a) ∧ proper (W T)
lemma ZbT {T R E} (h : Zu T R E = true) : Zzg T R := by
  simp only [Zu, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ Zai R, ZcT (W T) (Zai R) a := by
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
  · have : bit 0 (W T) = false := (ZC 0 T).trans h0; simp only [Zah, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (ZC 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [Zah, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, Zar, Zar] at hd; exact hd rfl
      · intro hh; rw [hh, ZaE, ZaE] at hd; exact hd rfl
lemma Zzh {u T R E K} (hB : Zu T R E = true) (h : ZB u (W T) K (Zai R).toFinset) :
    ZN u R T (K + 1) := by
  have b := ZbT hB
  exact Zef b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
lemma ZbA : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def Zal (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
lemma Zbr {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
lemma ZnJ {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (Zal ws a b d ka kb).length ≤ cap →
      ZB u T (cap - 1) (Zal ws a b d ka kb).toFinset) :
    ZB u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using ZX.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := ZdK tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, Zbr (hn.erase _) b, Zbr hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [ZaS, ZaS, er, he, her]
      exact ZaL a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := ZaG kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (Zal ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, ZaG ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (Zal ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := ZnB tail
    have len : (Zal ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def ZcB (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def Zaf (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def ZR (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def Zae (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
lemma ZcC (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((Zae rest a b z ka kb).map W).toFinset = (Zaf rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [Zae, Zaf, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
lemma Zeo (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (Zae rest a b z ka kb).length = (Zaf rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [Zae, Zaf, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
lemma Zkt {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ Zae rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [Zae, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
lemma Zhc {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (Zaf rest a b z ka kb).Nodup) :
    ((Zae rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((Zae rest a b z ka kb).map W).toFinset.card = (Zaf rest a b z ka kb).length := by
    rw [ZcC, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, Zeo]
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
lemma ZiA {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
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
lemma Zhd {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := ZiA h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => Zdk (h2 x hx) (h2 y hy) e⟩
def Zp (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, ZB u (W T) k (s.map W).toFinset
lemma Zq (u T k) : Zp u T k [] := fun _ h => by cases h
private lemma Zax {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || ZR z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || ZR z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact ZnI))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
lemma Zr {u R T E K W'} (hB : Zu T R E = true) (hI : Zp u T K W')
    (h : W'.contains (R.map xN) = true) : ZN u R T (K + 1) := by
  apply Zzh hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [Zai, List.map_map, Function.comp_def] using this
def Zj {R S : Type} (rows : S → R) (a : Zw R) : Zw S := fun r => a (rows r)
lemma ZhL {R S : Type} (rows : S → R) (k : Bool) (a : Zw R) (ws) :
    (kept k a ws).map (Zj rows) = kept k (Zj rows a) (ws.map (Zj rows)) := by cases k <;> rfl
lemma Zbv {R S : Type} (rows : S → R) (d) (a b : Zw R) :
    Zj rows (comb d a b) = comb d (Zj rows a) (Zj rows b) := by unfold comb; split_ifs <;> rfl
lemma ZiB {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (Zj rows goal) s (ws.map (Zj rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, ZhL, Zbv] at ih ⊢; exact Run.two op hd ka kb ih
lemma Zep {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Zz (Zj rows goal)) {roots : List (Zw S)} {p bank L}
    (hp : ZF u roots p bank) (hs : supply u bank (ws.map (Zj rows)))
    (hl : ∀ q bs, ZF u roots q bs → Zk u bs (Zj rows goal) → L ≤ q) :
    L + mass (ws.map (Zj rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (ZiB rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev ZA := Nat × Nat × List Nat × Bool
def Za (u : Bool) (R : List Nat) (T : Nat) (s : ZA) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ Zai R, Zk u (roots.map observe) (Zj f (observe a))) ∧
    ¬Zz (Zj f (observe (W T))) ∧
    ∀ p bank, ZF u (roots.map observe) p bank → Zk u bank (Zj f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def Zer : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && Zer xs
lemma ZnK {l : List Nat} (h : Zer l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [Zer, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def ZbB : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => ZbB vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
lemma ZcD (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
lemma Zpj (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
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
    rw [ZbB, ih _ _ hni, Zam, ZcD, decide_eq_false hne, Bool.and_false, Bool.or_false]
lemma ZiC (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (ZbB vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [ZbB, List.getElem_cons_zero]
      rw [ZbL vs _ _ v hv_not, Zam, ZcD, hw v (List.mem_cons_self ..), Zks, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [ZbB, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [Zam, ZcD, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def ZiD (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  Zer vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := ZbB vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
lemma Ze {u R T E R' E' G d L vs w flip} (_hB : Zu T R E = true) (hB' : Zu G R' E' = true)
    (hL : ZN u R' G L) (h : ZiD u R T R' G d vs w flip = true) : Za u R T (d, L, vs, flip) := by
  have b' := ZbT hB'
  simp only [ZiD, ZnH, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := ZnK hnd
  let f : Row → Row := fun r => ⟨ZbB vs w r.val, Zpj vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := ZC _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ Zai R, Zk u ((Zai R').map observe) (Zj f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : Zj f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, ZC, ZbA ⟨vs[j], hi6⟩ (f r), ZbA ⟨j, hj6⟩ r]
        exact ZiC vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : Zj f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, ZbA ⟨i, hi6⟩ (f r)]
        exact ZbL vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, Zai R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : Zj f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, ZC]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact Zbe b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : Zj f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, ZC]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => Zbe b'.2.2.2.2.2 (by rw [← ZaR (observe (W G))]; exact Zaz hc)
  · cases flip
    · have obs : Zj f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, ZC]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : Zj f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, ZC]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := ZaU hu ha
      rw [ZaR] at ha'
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
def ZiE (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => ZiE u (bif ZcB u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def ZiF (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Zw Row := Zj f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Zw Row)) (P : List Nat) : Prop := ∀ v ∈ P, Zk u bank (RF f v)
lemma ZbM (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := ZC _ _
lemma ZfX {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [ZC] at h; rw [ZbM, ZbM]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
lemma ZfY {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [ZbM]; exact Nat.zero_testBit _
lemma ZnL {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
lemma ZvY {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [ZC] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [ZbM, ZbM]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
lemma Zku {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Zz (RF f v) := by
      rw [← ZfX dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, ZfY]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, ZnL dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
lemma Zzi {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Zk u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← ZfX dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, ZfY]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, ZnL dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, ZvY dom] at e
    have e' := ZaU hu e; rwa [ZaR] at e'
lemma ZnM {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : ZcB u o = true) (hr : ZF u roots p bank) (hP : PS u f bank P)
    (ha : Zk u bank (RF f a)) (hb : Zk u bank (RF f b)) :
    ∃ next, ZF u roots (p + 1) next ∧ PS u f next P ∧ Zk u next (RF f (nb o a b)) ∧ ∀ v, Zk u bank v → Zk u next v := by
  obtain ⟨e, he, heq⟩ := Zpi u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [ZfW, heq, ZfU, Zbv]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := Zen (d := e) he ha hb
  refine ⟨_, ZF.two op hr hx hy, fun v hv => ZaF _ (hP v hv), ?_, fun v hv => ZaF _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
lemma Zkc {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Zk u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, ZfY⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
lemma ZnN {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : ZF u roots p bank)
    (hP : PS u f bank P) : ∃ next, ZF u roots (p + cs.length) next ∧ PS u f next (ZiE u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, ZF u roots (p + 1) next ∧ PS u f next (bif ZcB u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : ZcB u c.1
      · refine ⟨_, ZF.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => ZaF _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := ZnM c.1 _ _ ho hr hP (Zkc hP c.2.1) (Zkc hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev ZS := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def Zap (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then Zap u d P vs (Nat.add acc 1)
    else if avD u d P m then Zap u d P vs acc
    else none
def ZbU (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def ZfZ (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : ZS) : Bool :=
  match Zap u c.1 c.2.2.2 rest 0 with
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
  Zzi dom hP (by simpa only [av, avD] using h)
lemma ZbC {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), Zap u d P l acc = some s0 →
      (∀ v ∈ l, Zk u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [Zap, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold Zap at h; dsimp only at h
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
lemma Zkd {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, Zbq]; exact Nat.add_le_add (Zku dom v) ih
lemma Zhe {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Zw Row)) :
    ZbU d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [ZbU, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (Zku dom a) _
lemma Zke (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((Zaf rest a b z ka kb).map observe).map (Zj f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [Zaf, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def Zco (u : Bool) (_R : List Nat) (T : Nat) (c : ZS) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Zw Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Zz (Zj f (observe (W T))) ∧ ZF u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, ZF u (roots.map observe) p bank → Zk u bank (Zj f (observe (W T))) → c.2.1 ≤ p
lemma ZnO {u R T c k rest a b o ka kb} (hc : Zco u R T c) (ho : ZcB u o = true)
    (nd : (Zaf rest a b (nb o a b) ka kb).Nodup)
    (h : ZfZ u k rest a b (nb o a b) ka kb c = true) :
    ZB u (W T) k (Zaf rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold ZfZ at h
  cases hr0 : Zap u c.1 c.2.2.2 rest 0 with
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
        (sumc c.1 rest + cn c.1 (nb o a b)) + (ZbU c.1 ka a + ZbU c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = ZbU c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = ZbU c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', ZF u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Zk u bank' (RF f (nb o a b)) ∧
        (∀ v, Zk u bank v → Zk u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (ZbU c.1 ka a + ZbU c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := ZnM o a b ho hr hP (ZbN dom hP ha') (ZbN dom hP hb')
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
    have supp : supply u bank' (((Zaf rest a b (nb o a b) ka kb).map observe).map (Zj f)) := by
      rw [Zke]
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
    have bound := Zep f (Zph run _ nd rfl) nc r1 supp lo
    rw [Zke, Zbq] at bound
    have m1 := Zhe dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := Zhe dom kb b (rest.map (RF f))
    have m3 := Zkd dom rest
    have m4 := Zku dom (nb o a b)
    omega
def ZK (u : Bool) (Z : List ZA) (c : Nat × List (Nat × Nat × Nat)) : ZS :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, ZiE u (ZiF s.1 s.2.2.1) c.2)
lemma Zs {u R T} {Z : List ZA} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, Za u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (ZK u Z), Zco u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (ZiF (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [ZfX dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := ZnN q.2 (ZF.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [ZK, Nat.zero_add] using b1, b2, lo⟩
def Zbk (_l : List Nat) (v : Nat) : Nat := v
lemma ZnP : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (Zbk l a) = W (Zbk l b) → W a = W b := by
  intro l hl a b h
  exact h
def ZhM (_T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && l.isEmpty
lemma Zkv {u T k} (l : List Nat) (hT : ZhM T l = true) (s : List Nat)
    (h : ZB u (W T) k ((s.map (Zbk l)).map W).toFinset) : ZB u (W T) k (s.map W).toFinset := by
  rw [show (s.map (Zbk l)) = s from List.map_id s] at h
  exact h
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Empty
abbrev KwM := Empty
def Zv (q : KwD) : KwM := q
def Zkw (_T : Nat) (_q : KwD) : Bool := false
def ZnQ (_l : List Nat) (_q : KwM) : Bool := false
lemma Zpk {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : Zkw T q = true) (h : ZnQ l (Zv q) = true) : ZB false (W T) k (l.map W).toFinset := by
  cases q
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
lemma ZcS (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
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
lemma Zga (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := ZcS (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
lemma Zbl {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
lemma ZaP (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := Zga b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
lemma ZdN {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
lemma ZiG {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [ZT, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
lemma ZdO {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← ZiG hv]
  rw [ZaP, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
lemma Zbf {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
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
def ZY (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (ZY N m) (Nat.pow 2 N))
lemma ZcV (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (ZY N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [ZY, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := ZcV N m x hx
    change x * (1 + ZY N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (ZY N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * ZY N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + ZY N m * x * 2 ^ N < 2 ^ N + ZY N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = ZY N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * ZY N m + 1) * 2 ^ N := by rw [Nat.mul_comm (ZY N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
lemma ZcW (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (ZY N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (ZY N (m + 1)) = 2 ^ N * Nat.mul x (ZY N m) + x := by
      change x * (1 + ZY N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (ZY N m)]
      rw [Nat.mul_comm (ZY N m) x, Nat.mul_comm (x * ZY N m) (2 ^ N)]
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
      exact ZcW N m x hx i' j (by omega) hj
def Zaj (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif ZcU w m then blkM else 0) (Nat.mul (Zaj blkM pow2N w ms) pow2N)
lemma ZiH (N w : Nat) : ∀ P : List Nat,
    Zaj (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, Zaj, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := ZiH N w ps
    simp only [List.map_cons, Zaj, List.length_cons, Nat.succ_mul, ZaO]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change Zaj (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
lemma ZiI (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (Zaj (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, Zaj, Zam, ZaO]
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
      exact ZiI N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def ZO (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif ZcU w m then 1 else 0) (Nat.mul (ZO w ms) 2)
lemma Zcp (w : Nat) : ∀ Q : List Nat, ZO w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, ZO, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := Zcp w qs
    simp only [List.map_cons, ZO, List.length_cons, Nat.pow_succ, ZaO]
    change ((bif w.testBit q then 1 else 0) ||| (ZO w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
lemma ZdP (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (ZO w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, ZO, Zam, ZaO]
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
      exact ZdP w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
lemma Zgb {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    ZB uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := Zbf hlt hne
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
  · obtain ⟨v, hv, hvp, hvq⟩ := ZcR run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [ZC]; exact hpi.2) (by rw [ZC]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [ZC] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := Zbd run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [ZC, ZC, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [ZC, ZC]; exact hw0 x hx
def ZcE : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: ZcE 15 [x] xs
  | n + 1, acc, x :: xs => ZcE n (x :: acc) xs
def Zd (l : List α) : List (List α) := ZcE 16 [] l
lemma ZnR {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ ZcE k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold ZcE at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold ZcE at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold ZcE at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
lemma ZnS {l b : List α} {x : α} (hb : b ∈ Zd l) (hx : x ∈ b) : x ∈ l := by
  rcases ZnR hb hx with h | h
  · cases h
  · exact h
def ZbD (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
lemma ZcX {l : List α} {i : Nat} {x : α} (h : ZbD (Zd l) i = some x) : x ∈ l := by
  unfold ZbD at h
  cases hb : nth (Zd l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact ZnS (ZbJ hb) (ZbJ h)
abbrev ZH := List ZS × List KwD × List (List Nat) × List Nat × List Nat
def ZH.cuts (t : ZH) : List ZS := t.1
def ZH.kws (t : ZH) : List KwD := t.2.1
def ZH.perms (t : ZH) : List (List Nat) := t.2.2.1
def ZH.mts (t : ZH) : List Nat := t.2.2.2.1
def ZH.xts (t : ZH) : List Nat := t.2.2.2.2
def Zes (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List ZS)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match ZbD cuts i with
    | some c => ZfZ u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match ZbD kwms (Nat.sub i n0) with
      | some q => ZnQ (Zae rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), ZbD nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := Zae rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => ZR w s) else kd.all (fun w => ZR (Zbk l w) s))
    | _, _ => false
def ZV : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match ZV ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def ZbE (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZS)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if Zes u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def Zad (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZS)) (kwms : List (List KwM))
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
def ZaC (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZS)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || ZR z0 s then some hs
      else Zad true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || ZR z1 s then some hs1
      else Zad true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || ZR z2 s then some hs2
      else Zad true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || ZR z3 s then some hs3
    else Zad true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || ZR z0 s then some hs
      else Zad false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || ZR z1 s then some hs1
    else Zad false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def Zeg (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZS)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match ZaC u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => Zeg u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def Zgc (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZS)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match Zeg u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => Zgc u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def ZvZ (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := Zaj blkM pow2N w PM
  let vw := Nat.mul (ZO w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def Zkx (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List ZS)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(ZR T s)) then none
  else
    let winfo := s.map (ZvZ u blkM pow2N repM allM PM QM)
    Zgc u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (ZV winfo) 0 hs
def ZbV (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List ZS)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match Zkx u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => ZbV u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev ZE (u : Bool) (R : List Nat) (T : Nat) (t : ZH) : Prop :=
  (∀ c ∈ t.cuts, Zco u R T c) ∧ t.kws.all (Zkw T) = true ∧ t.perms.all (ZhM T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def Zet (T : Nat) (t : ZH) : Bool :=
  t.kws.all (Zkw T) && t.perms.all (ZhM T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
lemma Zx {u R T t} (hc : ∀ c ∈ t.cuts, Zco u R T c) (h : Zet T t = true) : ZE u R T t := by
  simp only [Zet, ZnH, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
lemma Zky {u R T t k next o rest a b ja jb i} (ht : ZE u R T t)
    (hn : ∀ s ∈ next, ZB u (W T) k (s.map W).toFinset)
    (ho4 : ZcB u o = true) (nk : (Zaf rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ Zae rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : Zes u k t.cuts.length (t.cuts.length + t.kws.length) next.length (Zd t.cuts) (Zd (t.kws.map Zv)) t.perms (Zd next) rest a b (nb o a b) ja jb i = true) :
    ZB u (W T) k (Zaf rest a b (nb o a b) ja jb).toFinset := by
  unfold Zes at hi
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
          have hall : ∀ x ∈ Zae rest a b (nb o a b) ja jb, ZR (Zbk l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (ZbJ hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [ZhM, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← ZcC]
          apply Zkv l hsym
          have hsub : (((Zae rest a b (nb o a b) ja jb).map (Zbk l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((Zae rest a b (nb o a b) ja jb).map (Zbk l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (Zbk l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, ZnP l hlt5 he⟩
            exact hgen _ (Zhc nk)
          have hcard : (s.map W).toFinset.card ≤ (((Zae rest a b (nb o a b) ja jb).map (Zbk l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (ZcX hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : ZbD (Zd (t.kws.map Zv)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← ZcC]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (ZcX hg)
          have hqok : Zkw T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (Zae rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [Zeo]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [Zaf, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact Zpk (Zhc nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : ZbD (Zd t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact ZnO (ht.1 q (ZcX hg)) ho4 nk hi
def ZaX (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def ZI (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
lemma Zeu (u : Bool) (P Q : List Nat) : ZI u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
lemma Zaa {u P Q m1 m2 l1 l2} (h1 : ZI u P Q m1 l1) (h2 : ZI u P Q m2 l2) :
    ZI u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [Zam, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
lemma ZaD {u P Q x} (hx : ZaX u P Q x) : ZI u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
lemma ZrE (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (ZO w (Q.map (Nat.pow 2))) (ZY Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    ZaX u P Q (w, Zaj (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (Zaj (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (Zaj (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := Zaj (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (ZO w (Q.map (Nat.pow 2))) (ZY N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := ZiH N w P
  have hvw : vw < 2 ^ (M * N) := ZcV N M (ZO w (Q.map (Nat.pow 2))) (Zcp w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact ZdN
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := ZiI N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [ZcW N M (ZO w (Q.map (Nat.pow 2))) (Zcp w Q) i j hi hj, ZdP w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, ZdO hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, ZT, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, ZaW, etu, etv']
    simp only [↓reduceIte]
lemma Zhf (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, ZaX u P Q x) →
    ZI u P Q ((ZV ws).headD 0) (ws.map Prod.fst)
  | [], _ => Zeu u P Q
  | x :: xs, hxs => by
    have ih := Zhf u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := ZaD (hxs x (List.mem_cons_self ..))
    unfold ZV
    cases hs : ZV xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [Zam, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact Zaa hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using Zaa hx ih
lemma Zev {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    ZI u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
lemma Zew {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    ZI u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ ZdN
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [ZT, ZdO hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [ZaW, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
lemma Zay (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (Zaf rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [Zaf, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
lemma ZcF {u : Bool} {R : List Nat} {T0 : Nat} {t : ZH} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : ZE u R T0 t) (hn : ∀ sx ∈ next, ZB u (W T0) k (sx.map W).toFinset)
    (ho4 : ZcB u o = true) (nk : (Zaf (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ Zae (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : ZI u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (Zaf (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : ZbE u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zd t.cuts) (Zd (t.kws.map Zv)) t.perms (Zd next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    ZB u (W T0) k (Zaf (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold ZbE at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : Zes u k t.cuts.length (t.cuts.length + t.kws.length) next.length (Zd t.cuts) (Zd (t.kws.map Zv)) t.perms (Zd next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact Zky ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact Zgb ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
lemma ZiJ {u : Bool} {R : List Nat} {T0 : Nat} {t : ZH} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : ZE u R T0 t) (hn : ∀ sx ∈ next, ZB u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : ZI u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : ZI u t.mts t.xts kaM [a]) (hkb : ZI u t.mts t.xts kbM [b])
    (hkz : ZI u t.mts t.xts kz [nb o a b])
    (hchk : Zad u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zd t.cuts) (Zd (t.kws.map Zv)) t.perms (Zd next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    ZB u (W T0) k (Zaf (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : ZcB u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [ZcB, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (Zaf (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := ZaG jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, ZaG ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases ZaA hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases ZaA h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ Zae (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases Zkt hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold Zad at hchk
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
        · exact ZcF ht hn opk nk sub rlen_eq hfit (Zaa hkR hkz) (Zay (prefWs ++ bsWs) a b z false false) hchk
        · exact ZcF ht hn opk nk sub rlen_eq hfit (by have h := Zaa (Zaa hkR hkz) hkb; rwa [List.append_assoc] at h) (Zay (prefWs ++ bsWs) a b z false true) h3
        · exact ZcF ht hn opk nk sub rlen_eq hfit (by have h := Zaa (Zaa hkR hkz) hka; rwa [List.append_assoc] at h) (Zay (prefWs ++ bsWs) a b z true false) h2
        · exact ZcF ht hn opk nk sub rlen_eq hfit (by have h := Zaa (Zaa hkR hkz) (Zaa hka hkb); rwa [List.append_assoc] at h) (Zay (prefWs ++ bsWs) a b z true true) h1
lemma Zjx {u : Bool} {R : List Nat} {T : Nat} {t : ZH} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : ZE u R T t) (hn : ∀ sx ∈ next, ZB u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : ZaX u t.mts t.xts (a, ua, va, kaM)) (hb : ZaX u t.mts t.xts (b, ub, vb, kbM))
    (hkR : ZI u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : ZaC u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zd t.cuts) (Zd (t.kws.map Zv)) t.perms (Zd next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    ZB u (W T) k (Zaf (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    ZiJ ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (ZaD ha) (ZaD hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold ZaC at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZR (Nat.land a b) s then some hs
        else Zad false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zd t.cuts) (Zd (t.kws.map Zv)) t.perms (Zd next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := Zax hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZR (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := Zev (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [ZT, ZT, Zam, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [ZT, ZT]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := Zax hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZR (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := Zev (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [ZT, Zam, ZT, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [Zam, Zam]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZR (Nat.land a b) s then some hs
        else Zad true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zd t.cuts) (Zd (t.kws.map Zv)) t.perms (Zd next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZR (Nat.lor a b) s then some hs1
          else Zad true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (Zd t.cuts) (Zd (t.kws.map Zv)) t.perms (Zd next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || ZR (Nat.xor a (Nat.land a b)) s then some hs2
            else Zad true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (Zd t.cuts) (Zd (t.kws.map Zv)) t.perms (Zd next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := Zax hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZR (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := Zew (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [ZT, ZT]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := Zax hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZR (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := Zew (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [Zam, Zam]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := Zax hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || ZR (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := Zew (u := true) (z := nb 2 a b) (@Zbl ua ub _ ha.1) (@Zbl va vb _ ha.2.1) (fun i j hi hj => by
              rw [ZaP, ZaP, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [ZaW, ZT, ZaW, ZT]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := Zax hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || ZR (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := Zew (u := true) (z := nb 3 a b) (@Zbl ub ua _ hb.1) (@Zbl vb va _ hb.2.1) (fun i j hi hj => by
              rw [ZaP, ZaP, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [ZaW, ZT, ZaW, ZT]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
lemma Zkf {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List ZS)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, ZaX u P Q x) → ZI u P Q prefK prefWs →
    Zeg u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (ZV ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      ZI u P Q kRest (pW ++ bW) ∧
      ZaC u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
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
      have hsuf := Zhf u P Q tl htl
      unfold Zeg at hgo
      cases hst : ZV tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), ZV l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold ZV; cases ZV tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : ZV (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold ZV; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : ZI u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := Zaa hkP hsf_cov
        cases hpk_eq : ZaC u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : ZI u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := Zaa (ZaD hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : Zeg u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (ZV tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
lemma ZrF {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List ZS)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, ZaX u P Q x) → ZI u P Q prefK prefWs →
    Zgc u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (ZV ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        ZI u P Q kRest (pW ++ bW) ∧
        ZaC u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        ZI u P Q kRest (pW ++ bW) ∧
        ZaC u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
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
      unfold Zgc at hgo
      cases hst : ZV tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), ZV l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold ZV; cases ZV tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : ZV (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold ZV; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : Zeg u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : Zeg u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (ZV tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := Zkf tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := Zkf tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : ZI u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := Zaa (ZaD hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : Zgc u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (ZV tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
lemma Zwa {u R T E t k next s hs hs_out} (hB : Zu T R E = true) (ht : ZE u R T t)
    (hn : ∀ sx ∈ next, ZB u (W T) k (sx.map W).toFinset)
    (h : Zkx u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZY t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (Zd t.cuts) (Zd (t.kws.map Zv)) t.perms (Zd next) s hs = some hs_out) :
    ZB u (W T) (k + 1) (s.map W).toFinset := by
  have b := ZbT hB
  unfold Zkx at h
  dsimp only at h
  cases hpre : asc s && !(ZR T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := Zhd ha
    have lt := (ZiA ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := Zdk (lt x hx) b.1 e; subst this
      have : ZR x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (ZvZ u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (ZY t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, ZaX u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact ZrE u t.mts t.xts (lt w hw)
    apply ZnJ ndW hTm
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
    have hgo' : Zgc u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (Zd t.cuts) (Zd (t.kws.map Zv)) t.perms (Zd next)
        s [] winfo s (ZV winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := ZrF winfo s [] 0 hs hs_out hfst.symm hwinfo (Zeu u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        ZaX u t.mts t.xts (p1, u1, v1, k1) → ZaX u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        ZI u t.mts t.xts kRest (pW ++ bW) →
        ZaC u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zd t.cuts) (Zd (t.kws.map Zv)) t.perms (Zd next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        ZB u (W T) k (Zaf (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact Zjx ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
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
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (ZfW d a c) fits
      have e : (Zal (s.map W) (W a) (W c) d ka kb).toFinset = (Zaf (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold Zal Zaf; rw [ZfW]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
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
      have hfl := ZnA hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [ZfW]; exact (Ziv hd _ _).symm) fits
      have e : (Zal (s.map W) (W a) (W c) d ka kb).toFinset = (Zaf (pW ++ bW) c a (nb (Zct d) c a) kb ka).toFinset := by
        unfold Zal Zaf; rw [ZfW, Ziv hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
lemma ZcY {u R T E t k next} (hB : Zu T R E = true) (ht : ZE u R T t)
    (hn : ∀ sx ∈ next, ZB u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    ZbV u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZY t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (Zd t.cuts) (Zd (t.kws.map Zv)) t.perms (Zd next) Ws hs = true →
    Zp u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold ZbV at hl
    cases h1 : Zkx u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZY t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (Zd t.cuts) (Zd (t.kws.map Zv)) t.perms (Zd next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact Zwa hB ht hn h1
      · exact ZcY hB ht hn ss hs' hl st hst
def ZnT (t : ZH) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (ZY t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def ZD (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : ZH)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List ZS)) (kwms : List (List KwM)) : Prop :=
  Zu T R E = true ∧ ZE u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = ZY t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = Zd t.cuts ∧ kwms = Zd (t.kws.map Zv)
lemma Zt {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : Zu T R E = true) (ht : ZE u R T t)
    (hc : ZnT t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    ZD u R T E t n0 n1 blkM M N pow2N repM allM PM QM (Zd t.cuts) (Zd (t.kws.map Zv)) := by
  simp only [ZnT, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
lemma Zf {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : ZD u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : Zp u T k next) (hnl : nl = next.length) (hnx : nx = Zd next)
    (h : ZbV u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    Zp u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact ZcY hB ht hI Wpart hs h
def Zex (cs : List (List Nat)) (i : Nat) : Nat :=
  match ZbD cs i with | some v => v | none => 0
def ZiK : List Nat → List Nat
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
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: ZiK ws
def Zgd (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => Zgd v n (v :: acc)
def ZbF (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := Zex pal b
      ZbF pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := Zex pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        ZbF pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            ZbF pal prev n rest2 (Zgd prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else ZbF pal prev n rest (Zgd prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := Zex pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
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
  ZbF pal 0 tokens (ZiK ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def Zab : List Sig := Zai [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (Zab.getD i.val zero)
lemma ZrG : List.ofFn (fun i : Fin 6 => Zab.getD i.val zero) = Zab := rfl
lemma sampled (r : Row) : List.ofFn (sample r) = Zab.map (bit r) := by rw [← ZrG, List.map_ofFn]; rfl
lemma ZnU : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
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
lemma Zhg (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (ZC r (xN 0)).trans (ZbA 0 r)
  | ⟨1, _⟩ => exact (ZC r (xN 1)).trans (ZbA 1 r)
  | ⟨2, _⟩ => exact (ZC r (xN 2)).trans (ZbA 2 r)
  | ⟨3, _⟩ => exact (ZC r (xN 3)).trans (ZbA 3 r)
  | ⟨4, _⟩ => exact (ZC r (xN 4)).trans (ZbA 4 r)
  | ⟨5, _⟩ => exact (ZC r (xN 5)).trans (ZbA 5 r)
lemma ZnV (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (Zhg r)
  rw [he]; exact ZnU r
lemma ZiL (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [ZC]; simp only [fOf, ZnV]
lemma Zkg (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates Zab).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← ZnF, Ziy _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def ZhN (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
lemma ZiM (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (ZhN b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [Zhg]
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
lemma Zjy (x : Fin 6 → Bool) :
    sample (ZhN (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [ZiM]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
lemma Zjz {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates Zab).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates Zab).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← Zjy x]
  change (C.wires (List.ofFn (sample (ZhN (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← Zkg C h C.output (ZhN (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', ZiL]
lemma ZnW (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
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
      exact ZnW g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma Zbg (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, ZJ g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [ZJ, h, Bool.true_eq_false] at this
private lemma Zey (gs : List Gate) (h : gs.countP ZJ = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ ZJ g = true ∧
      (∀ x ∈ pre, ZJ x = false) ∧ (∀ x ∈ post, ZJ x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : ZJ g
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
      have hz0 : gs.countP ZJ = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : ZJ x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma ZbW (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma ZbX (p q : Nat) (hle : p &&& q = p) :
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
private lemma Zez {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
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
private lemma Zbw (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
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
private lemma ZiN (gs : List Gate) :
    gs.countP ZJ + gs.countP (fun q => !ZJ q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases ZJ g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def Zkz (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
def ZG (T : Sig) : Nat → Nat → Nat → Finset Sig → Prop
  | 0, _, _, S => S = {T} ∧ proper T
  | n + 1, k, m, S => (S = {T} ∧ proper T) ∨
      (∃ (U : Finset Sig) (a b : Sig) (d : Nat), d < 2 ∧ 0 < k ∧ S = insert a (insert b U) ∧ proper a ∧ proper b ∧
        a ≠ b ∧ bin d a b ∉ insert a (insert b U) ∧ ZG T n (k - 1) m (insert (bin d a b) U)) ∨
      (∃ (U : Finset Sig) (a : Sig), 0 < m ∧ S = insert a U ∧ proper a ∧ neg a ∉ insert a U ∧
        ZG T n k (m - 1) (insert (neg a) U))
lemma ZG.ind {T : Sig} {motive : Nat → Nat → Finset Sig → Prop}
    (stop : ∀ k m, proper T → motive k m {T})
    (two : ∀ {k m U a b d}, d < 2 → 0 < k → proper a → proper b → a ≠ b → bin d a b ∉ insert a (insert b U) →
      motive (k - 1) m (insert (bin d a b) U) → motive k m (insert a (insert b U)))
    (one : ∀ {k m U a}, 0 < m → proper a → neg a ∉ insert a U → motive k (m - 1) (insert (neg a) U) →
      motive k m (insert a U)) :
    ∀ {n k m S}, ZG T n k m S → motive k m S := by
  intro n
  induction n with
  | zero => intro k m S h; obtain ⟨rfl, hp⟩ := h; exact stop k m hp
  | succ n ih =>
    intro k m S h
    rcases h with ⟨rfl, hp⟩ | ⟨U, a, b, d, hd, hk, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm, rfl, ha, hf, t⟩
    · exact stop k m hp
    · exact two hd hk ha hb hab hf (ih t)
    · exact one hm ha hf (ih t)
lemma ZG.stop' {T : Sig} (n k m : Nat) (hp : proper T) : ZG T n k m {T} := by
  cases n
  · exact ⟨rfl, hp⟩
  · exact Or.inl ⟨rfl, hp⟩
lemma ZG.two' {T : Sig} {n k m U a b d} (hd : d < 2) (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hf : bin d a b ∉ insert a (insert b U)) (t : ZG T n k m (insert (bin d a b) U)) :
    ZG T (n + 1) (k + 1) m (insert a (insert b U)) :=
  Or.inr (Or.inl ⟨U, a, b, d, hd, Nat.succ_pos _, rfl, ha, hb, hab, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
lemma ZG.one' {T : Sig} {n k m U a} (ha : proper a) (hf : neg a ∉ insert a U)
    (t : ZG T n k m (insert (neg a) U)) : ZG T (n + 1) k (m + 1) (insert a U) :=
  Or.inr (Or.inr ⟨U, a, Nat.succ_pos _, rfl, ha, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
lemma ZG.mono {T : Sig} : ∀ {n k m S}, ZG T n k m S → ∀ {k' m'}, k ≤ k' → m ≤ m' → ZG T n k' m' S := by
  intro n
  induction n with
  | zero => intro k m S h k' m' _ _; exact h
  | succ n ih =>
    intro k m S h k' m' hk hm
    rcases h with h | ⟨U, a, b, d, hd, hk0, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm0, rfl, ha, hf, t⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨U, a, b, d, hd, by omega, rfl, ha, hb, hab, hf, ih t (by omega) hm⟩)
    · exact Or.inr (Or.inr ⟨U, a, by omega, rfl, ha, hf, ih t hk (by omega)⟩)
lemma ZG.proper_mem {T : Sig} {n k m S} (h : ZG T n k m S) : ∀ x ∈ S, proper x := by
  refine ZG.ind (motive := fun _ _ S => ∀ x ∈ S, proper x) ?_ ?_ ?_ h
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
lemma ZG.size {T : Sig} {n k m S} (h : ZG T n k m S) : S.card ≤ k + 1 := by
  refine ZG.ind (motive := fun k _ S => S.card ≤ k + 1) ?_ ?_ ?_ h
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
lemma ZG.diff {T : Sig} {n k m S} (h : ZG T n k m S) :
    ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a := by
  refine ZG.ind (motive := fun _ _ S => ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a) ?_ ?_ ?_ h
  · intro _ _ _ r s hd; exact ⟨T, Finset.mem_singleton_self _, hd⟩
  · intro k m U a b d _ _ _ _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · by_cases ea : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), fun eb => hne ?_⟩
        rw [Zaw, Zaw, ea, eb]
      · exact ⟨a, Finset.mem_insert_self _ _, ea⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv), hne⟩
  · intro k m U a _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · refine ⟨a, Finset.mem_insert_self _ _, fun e => hne ?_⟩
      rw [Zak, Zak, e]
    · exact ⟨v, Finset.mem_insert_of_mem hv, hne⟩
def LeS (S : Finset Sig) (r s : Row) : Prop := ∀ e ∈ S, bit r e = true → bit s e = true
lemma Zdl {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2) {r s : Row}
    (h : LeS (insert a (insert b U)) r s) : LeS (insert (bin d a b) U) r s := by
  intro e he hr
  rcases Finset.mem_insert.mp he with rfl | he
  · have ha := h a (Finset.mem_insert_self _ _)
    have hb := h b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    rw [Zaw] at hr ⊢
    have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl
    · simp only [ite_true, Bool.and_eq_true] at hr ⊢; exact ⟨ha hr.1, hb hr.2⟩
    · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true] at hr ⊢
      exact hr.imp ha hb
  · exact h e (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he)) hr
lemma ZG.markov {T : Sig} {n k m S} (h : ZG T n k m S) :
    (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False) := by
  refine ZG.ind (motive := fun _ m S => (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False)) ?_ ?_ ?_ h
  · intro _ _ _
    refine ⟨fun _ r s hl hr => hl T (Finset.mem_singleton_self _) hr, ?_⟩
    intro _ r1 r2 _ _ h12 _ _ t1 t2 _ _
    rw [h12 T (Finset.mem_singleton_self _) t1] at t2; exact Bool.noConfusion t2
  · intro k m U a b d hd _ _ _ _ _ ih
    exact ⟨fun hm r s hl => ih.1 hm r s (Zdl hd hl),
      fun hm r1 r2 r3 r4 h12 h23 h34 => ih.2 hm r1 r2 r3 r4 (Zdl hd h12) (Zdl hd h23) (Zdl hd h34)⟩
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
noncomputable def fmass (f : Row → Row) (S : Finset Sig) : Nat := ∑ s ∈ S, cost (Zj f (observe s))
lemma ZaY (f : Row → Row) (x : Sig) (V : Finset Sig) :
    fmass f (insert x V) ≤ cost (Zj f (observe x)) + fmass f V := by
  classical
  by_cases hx : x ∈ V
  · rw [Finset.insert_eq_of_mem hx]; omega
  · unfold fmass; rw [Finset.sum_insert hx]
lemma ZcZ (f : Row → Row) {x : Sig} {V : Finset Sig} (hx : x ∉ V) :
    fmass f (insert x V) = cost (Zj f (observe x)) + fmass f V := by
  classical
  unfold fmass; rw [Finset.sum_insert hx]
lemma Zas (f : Row → Row) (a : Sig) :
    Zj f (observe (neg a)) = inv (Zj f (observe a)) := by
  rw [Zkb]; rfl
lemma ZG.contract {T : Sig} {n k m S} (h : ZG T n k m S) (f : Row → Row)
    (nc : ¬Zz (Zj f (observe T))) :
    ∀ {roots : List (Zw Row)} {p bank}, ZF true roots p bank →
      (∀ s ∈ S, Zk true bank (Zj f (observe s))) →
      ∃ q next, ZF true roots q next ∧ Zk true next (Zj f (observe T)) ∧ q + fmass f S ≤ p + k := by
  refine ZG.ind (motive := fun k _ S => ∀ {roots : List (Zw Row)} {p bank}, ZF true roots p bank →
      (∀ s ∈ S, Zk true bank (Zj f (observe s))) →
      ∃ q next, ZF true roots q next ∧ Zk true next (Zj f (observe T)) ∧ q + fmass f S ≤ p + k) ?_ ?_ ?_ h
  · intro k _ _ roots p bank hp hs
    refine ⟨p, bank, hp, hs T (Finset.mem_singleton_self _), ?_⟩
    unfold fmass; rw [Finset.sum_singleton]; simp only [cost, nc, ite_false]; omega
  · intro k m U a b d hd hk _ _ _ hf ih roots p bank hp hs
    have ha := hs a (Finset.mem_insert_self _ _)
    have hb := hs b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨q1, n1, r1, hz, inc, le1⟩ := ZdM roots d (Or.inl hd) hp ha hb
    rw [← Zbv, ← ZfU] at hz le1
    have hs' : ∀ s ∈ insert (bin d a b) U, Zk true n1 (Zj f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hz
      · exact inc _ (hs s (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm)))
    obtain ⟨q, nx, r2, hT, le2⟩ := ih r1 hs'
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [ZcZ f hu] at le2
    have m1 := ZaY f a (insert b U)
    have m2 := ZaY f b U
    exact ⟨q, nx, r2, hT, by omega⟩
  · intro k m U a _ _ hf ih roots p bank hp hs
    have hs' : ∀ s ∈ insert (neg a) U, Zk true bank (Zj f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · rw [Zas]; exact ZaU rfl (hs a (Finset.mem_insert_self _ _))
      · exact hs s (Finset.mem_insert_of_mem hm)
    obtain ⟨q, nx, r2, hT, le2⟩ := ih hp hs'
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [ZcZ f hu, Zas, Zee] at le2
    have m1 := ZaY f a U
    exact ⟨q, nx, r2, hT, by omega⟩
def ZaQ (T Tp : Nat) : Bool := Nat.blt T (2 ^ 64) && (Nat.beq T Tp || Nat.beq T (Nat.xor Tp full))
lemma ZeA {x : Nat} : W (Nat.xor x full) = neg (W x) := by
  apply Zao; intro r; rw [Zak, ZC, ZC, ZaW]
  have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
  rw [hfr]; cases x.testBit r.val <;> rfl
lemma Zdm {T Tp : Nat} (h : ZaQ T Tp = true) : W T = W Tp ∨ W T = neg (W Tp) := by
  simp only [ZaQ, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with e | e
  · exact Or.inl (by rw [Nat.eq_of_beq_eq_true e])
  · exact Or.inr (by rw [Nat.eq_of_beq_eq_true e, ZeA])
lemma Zhh {T Tp : Nat} (h : ZaQ T Tp = true) (f : Row → Row) {bank : List (Zw Row)}
    (ha : Zk true bank (Zj f (observe (W T)))) : Zk true bank (Zj f (observe (W Tp))) := by
  rcases Zdm h with e | e
  · rwa [← e]
  · rw [e, Zas] at ha
    have := ZaU rfl ha; rwa [ZaR] at this
lemma Zwb {T Tp : Nat} (h : ZaQ T Tp = true) (f : Row → Row)
    (nc : ¬Zz (Zj f (observe (W Tp)))) : ¬Zz (Zj f (observe (W T))) := by
  rcases Zdm h with e | e
  · rwa [e]
  · rw [e, Zas]; intro hc; exact nc (ZaR (Zj f (observe (W Tp))) ▸ Zaz hc)
def ZbO (k : Nat) (l : List Nat) (c : ZS) : Bool :=
  match Zap true c.1 c.2.2.2 l 0 with
  | none => false
  | some s0 => Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s0)
lemma ZkA (f : Row → Row) {l : List Nat} (nd : (l.map W).Nodup) :
    fmass f (l.map W).toFinset = mass (l.map (RF f)) := by
  classical
  unfold fmass mass
  rw [List.sum_toFinset _ nd, List.map_map, List.map_map]
  rfl
lemma Zpl {R : List Nat} {T Tp k : Nat} {l : List Nat} {c : ZS} (hc : Zco true R Tp c) (hr : ZaQ T Tp = true)
    (nd : (l.map W).Nodup) (h : ZbO k l c = true) : ∀ n m, ¬ZG (W T) n k m (l.map W).toFinset := by
  intro n m run
  obtain ⟨f, roots, bank, dom, nc, hreach, hP, lo⟩ := hc
  unfold ZbO at h
  cases hr0 : Zap true c.1 c.2.2.2 l 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h
    simp only [Nat.blt_eq, Nat.add_eq] at h
    obtain ⟨h1, hs0⟩ := ZbC dom hP l 0 s0 hr0
    have hs : ∀ s ∈ (l.map W).toFinset, Zk true bank (Zj f (observe s)) := by
      intro s hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      exact h1 x hx
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract f (Zwb hr f nc) hreach hs
    have hb := lo q nx r2 (Zhh hr f hT)
    rw [ZkA f nd] at le2
    have := Zkd dom l
    omega
def tbP (w r : Nat) : Bool := ZcU w (Nat.pow 2 r)
lemma ZnX (w r : Nat) : tbP w r = w.testBit r := ZaO w r
def Zdn (T m p q : Nat) (l : List Nat) : Bool :=
  Nat.blt p 64 && Nat.blt q 64 && tbP T p && !(tbP T q) &&
  l.all (fun e => bif Nat.beq m 0 then (!(tbP e p) || tbP e q) else (tbP e p == tbP e q))
lemma ZiO {T k m p q : Nat} {l : List Nat} (h : Zdn T m p q l = true) :
    ∀ n, ¬ZG (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [Zdn, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', List.all_eq_true, ZnX] at h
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
def Zcu (T m c : Nat) (l : List Nat) : Bool :=
  let r1 := c % 64
  let r2 := c / 64 % 64
  let r3 := c / 4096 % 64
  let r4 := c / 262144 % 64
  Nat.ble m 1 && tbP T r1 && !(tbP T r2) && tbP T r3 && !(tbP T r4) &&
  l.all (fun e => (!(tbP e r1) || tbP e r2) && (!(tbP e r2) || tbP e r3) && (!(tbP e r3) || tbP e r4))
lemma Zhi {T k m c : Nat} {l : List Nat} (h : Zcu T m c l = true) :
    ∀ n, ¬ZG (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [Zcu, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', List.all_eq_true, ZnX, Bool.or_eq_true] at h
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
def ZkB (T p q : Nat) : Bool := Nat.blt p 64 && Nat.blt q 64 && tbP T p && !(tbP T q)
def ZhO (m p q : Nat) (l : List Nat) : Bool :=
  l.all (fun e => bif Nat.beq m 0 then (!(tbP e p) || tbP e q) else (tbP e p == tbP e q))
lemma Zpm {T m p q : Nat} {l : List Nat} (h1 : ZkB T p q = true) (h2 : ZhO m p q l = true) :
    Zdn T m p q l = true := by
  unfold Zdn; unfold ZkB at h1; unfold ZhO at h2; rw [h1, h2]; rfl
def ZiP (T c : Nat) : Bool :=
  tbP T (c % 64) && !(tbP T (c / 64 % 64)) && tbP T (c / 4096 % 64) && !(tbP T (c / 262144 % 64))
def ZeB (m c : Nat) (l : List Nat) : Bool :=
  Nat.ble m 1 && l.all (fun e => (!(tbP e (c % 64)) || tbP e (c / 64 % 64)) && (!(tbP e (c / 64 % 64)) || tbP e (c / 4096 % 64)) &&
    (!(tbP e (c / 4096 % 64)) || tbP e (c / 262144 % 64)))
lemma ZnY {T m c : Nat} {l : List Nat} (h1 : ZiP T c = true) (h2 : ZeB m c l = true) :
    Zcu T m c l = true := by
  unfold ZiP at h1; unfold ZeB at h2; unfold Zcu
  simp only [Bool.and_eq_true] at h1 h2 ⊢
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := h1
  obtain ⟨b1, b2⟩ := h2
  exact ⟨⟨⟨⟨⟨b1, a1⟩, a2⟩, a3⟩, a4⟩, b2⟩
def ZaZ (w : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => bif Nat.beq x w then xs else x :: ZaZ w xs
def Zdo (s : List Nat) (k m a b : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  [0, 1].flatMap fun o =>
    let z := nb o a b
    bif Nat.beq z 0 || Nat.beq z full || ZR z s then [] else
    [true, false].flatMap fun ka => [true, false].map fun kb => (z :: kept ka a (kept kb b rest), k - 1, m)
def Zdp (s : List Nat) (k m a : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  let z := Nat.xor a full
  bif ZR z s then [] else
  [true, false].map fun ka => (z :: kept ka a rest, k, m - 1)
def Zbs (s : List Nat) (k m : Nat) : List (List Nat × Nat × Nat) :=
  (bif Nat.blt 0 k then s.flatMap (fun a => s.flatMap (fun b =>
      bif Nat.blt a b then Zdo s k m a b (ZaZ b (ZaZ a s)) else [])) else []) ++
  (bif Nat.blt 0 m then s.flatMap (fun a => Zdp s k m a (ZaZ a s)) else [])
abbrev Zl := List Nat × Nat × Nat
def Zbh (T : Nat) (cuts : List ZS) (D : List Zl) (CH : List Nat) (kid : List Nat) (k m h : Nat) : Bool :=
  bif Nat.blt h cuts.length then (match nth cuts h with | some c => ZbO k kid c | none => false) else
  let h1 := h - cuts.length
  bif Nat.blt h1 D.length then (match nth D h1 with
    | some e => Nat.ble k e.2.1 && Nat.ble m e.2.2 && Nat.beq e.1.length kid.length && kid.all (fun x => ZR x e.1)
    | none => false) else
  let h2 := h1 - D.length
  bif Nat.blt h2 4096 then Zdn T m (h2 / 64) (h2 % 64) kid else
  match nth CH (h2 - 4096) with
  | some c => Zcu T m c kid
  | none => false
def Zdq (T : Nat) (CP : List Nat) (kid : List Nat) (m : Nat) : Bool :=
  CP.any (fun c => bif Nat.blt c 4096 then ZhO m (c / 64) (c % 64) kid else ZeB m (c - 4096) kid)
def Zdr (T : Nat) (CP : List Nat) : Bool :=
  CP.all (fun c => bif Nat.blt c 4096 then ZkB T (c / 64) (c % 64) else ZiP T (c - 4096))
def Zaq (T : Nat) (cuts : List ZS) (D : List Zl) (CH CP : List Nat) : List (List Nat × Nat × Nat) → List Nat → Option (List Nat)
  | [], hs => some hs
  | (kid, k, m) :: ks, hs =>
    bif Nat.blt (k + 1) kid.length || Zdq T CP kid m then Zaq T cuts D CH CP ks hs else
    match hs with
    | [] => none
    | h :: hs' => bif Zbh T cuts D CH kid k m h then Zaq T cuts D CH CP ks hs' else none
def ZcG (T : Nat) (cuts : List ZS) (D : List Zl) (CH CP : List Nat) (e : Zl) (hs : List Nat) : Option (List Nat) :=
  bif asc e.1 && !(ZR T e.1) then Zaq T cuts D CH CP (Zbs e.1 e.2.1 e.2.2) hs else none
def Zdi (T : Nat) (cuts : List ZS) (D : List Zl) (CH CP : List Nat) : List Zl → List Nat → Bool
  | [], _ => true
  | e :: es, hs => match ZcG T cuts D CH CP e hs with
    | none => false
    | some hs' => Zdi T cuts D CH CP es hs'
def ZqN (WS : List (List Nat)) (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, c => bif Nat.beq c 0 then [] else Zex WS (c % B - 1) :: ZqN WS B f (c / B)
def Zo (WS : List (List Nat)) (B t : Nat) (cs : List Nat) : List Zl :=
  cs.map (fun c => (ZqN WS B 16 (c / 4), t - c % 4, c % 4))
def unW (n : Nat) : Nat → List Nat
  | 0 => []
  | f + 1 => n % 18446744073709551616 :: unW (n / 18446744073709551616) f
def unB (b x : Nat) : Nat → List Nat
  | 0 => []
  | f + 1 => x % 2 ^ b :: unB b (x / 2 ^ b) f
def Zn (nc nD : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | p, h :: hs =>
    bif Nat.ble 1048576 h then (nc + (p + (h - 1048576) - 128)) :: Zn nc nD (p + (h - 1048576) - 128) hs
    else h :: Zn nc nD (bif Nat.ble nc h && Nat.blt h (nc + nD) then h - nc else p) hs
def ZqO (T : Nat) (e : Zl) : Prop := ∀ n, ¬ZG (W T) n e.2.1 e.2.2 (e.1.map W).toFinset
def Zg (T : Nat) (D : List Zl) : Prop := ∀ e ∈ D, ZqO T e
lemma ZeC (T : Nat) : Zg T [] := fun _ h => by cases h
lemma Zc {T D1 D2} (h1 : Zg T D1) (h2 : Zg T D2) : Zg T (D1 ++ D2) := by
  intro e he; rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact h2 e h
lemma ZbP {T cuts D CH CP} : ∀ (ks : List (List Nat × Nat × Nat)) (hs r : List Nat),
    Zaq T cuts D CH CP ks hs = some r → ∀ x ∈ ks, (Nat.blt (x.2.1 + 1) x.1.length || Zdq T CP x.1 x.2.2) = true ∨
      ∃ h, Zbh T cuts D CH x.1 x.2.1 x.2.2 h = true
  | [], _, _, _ => fun _ hx => by cases hx
  | (kid, k, m) :: ks, hs, r, hc => by
    intro x hx
    unfold Zaq at hc
    cases he : (Nat.blt (k + 1) kid.length || Zdq T CP kid m)
    · rw [he] at hc; simp only [Bool.cond_false] at hc
      cases hs with
      | nil => cases hc
      | cons h hs' =>
        simp only at hc
        cases hh : Zbh T cuts D CH kid k m h
        · rw [hh] at hc; cases hc
        · rw [hh] at hc; simp only [Bool.cond_true] at hc
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inr ⟨h, hh⟩
          · exact ZbP ks hs' r hc x hx
    · rw [he] at hc; simp only [Bool.cond_true] at hc
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl he
      · exact ZbP ks hs r hc x hx
lemma Zpn {R : List Nat} {Tp T : Nat} {cuts : List ZS} {D : List Zl} {CH CP : List Nat}
    (hraw : ZaQ T Tp = true) (hcuts : ∀ x ∈ cuts, Zco true R Tp x) (hD : Zg T D) (hH : Zdr T CP = true)
    {kid : List Nat} {k m : Nat} (nd : (kid.map W).Nodup)
    (h : (Nat.blt (k + 1) kid.length || Zdq T CP kid m) = true ∨ ∃ h, Zbh T cuts D CH kid k m h = true) :
    ∀ n, ¬ZG (W T) n k m (kid.map W).toFinset := by
  intro n run
  rcases h with h | ⟨hh, h⟩
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · have := run.size
      rw [List.toFinset_card_of_nodup nd, List.length_map] at this
      simp only [Nat.blt_eq] at h; omega
    · obtain ⟨c, hcm, hc⟩ := List.any_eq_true.mp h
      have hh := List.all_eq_true.mp hH c hcm
      cases hb : Nat.blt c 4096
      · rw [hb] at hc hh; exact Zhi (ZnY hh hc) n run
      · rw [hb] at hc hh; exact ZiO (Zpm hh hc) n run
  unfold Zbh at h
  cases hb : Nat.blt hh cuts.length
  · rw [hb] at h; simp only [Bool.cond_false] at h
    cases hb1 : Nat.blt (hh - cuts.length) D.length
    · rw [hb1] at h; simp only [Bool.cond_false] at h
      cases hb2 : Nat.blt (hh - cuts.length - D.length) 4096
      · rw [hb2] at h; simp only [Bool.cond_false] at h
        cases hn : nth CH (hh - cuts.length - D.length - 4096) with
        | none => rw [hn] at h; exact Bool.noConfusion h
        | some c => rw [hn] at h; exact Zhi h n run
      · rw [hb2] at h; simp only [Bool.cond_true] at h
        exact ZiO h n run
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
      exact Zpl (hcuts c (ZbJ hn)) hraw nd h n m run
lemma ZcH {w : Nat} (hw : w < 2 ^ 64) : ∀ (l : List Nat), (∀ x ∈ l, x < 2 ^ 64) →
    (ZaZ w l).map W = (l.map W).erase (W w)
  | [], _ => rfl
  | x :: xs, h => by
    have ih := ZcH hw xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases e : x = w
    · subst e; simp only [ZaZ, Nat.beq_refl, Bool.cond_true, List.map_cons, List.erase_cons_head]
    · have ne : W x ≠ W w := fun h' => e (Zdk (h x (List.mem_cons_self ..)) hw h')
      simp only [ZaZ, nbeq e, Bool.cond_false, List.map_cons]
      rw [List.erase_cons_tail (by simpa only [beq_iff_eq] using ne), ih]
lemma ZiQ (w : Nat) : ∀ (l : List Nat), ∀ x ∈ ZaZ w l, x ∈ l
  | [], _, h => by cases h
  | y :: ys, x, h => by
    unfold ZaZ at h
    cases hb : Nat.beq y w
    · rw [hb] at h; simp only [Bool.cond_false] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ZiQ w ys x h)
    · rw [hb] at h; simp only [Bool.cond_true] at h
      exact List.mem_cons_of_mem _ h
lemma ZnZ {d : Nat} (hd : d < 2) (a b : Sig) : bin d a b = bin d b a := by
  have : d = 0 ∨ d = 1 := by omega
  rcases this with rfl | rfl
  · simp only [bin, ite_true, BitVec.and_comm]
  · simp only [bin, Nat.reduceEqDiff, ite_false, ite_true, BitVec.or_comm]
lemma Zkh {z : Nat} {s : List Nat} (h : z ∈ s) : ZR z s = true :=
  List.any_eq_true.mpr ⟨z, h, Nat.beq_refl z⟩
lemma Zpo (X : Sig) (U : Finset Sig) :
    (if decide (X ∈ U) then insert X (U.erase X) else U.erase X) = U := by
  by_cases h : X ∈ U
  · simp only [decide_eq_true h, ite_true, Finset.insert_erase h]
  · simp only [decide_eq_false h, Bool.false_eq_true, ite_false, Finset.erase_eq_of_notMem h]
lemma ZiR {z : Nat} {s : List Nat} (h : W z ∉ (s.map W).toFinset) : ZR z s = false := by
  cases hm1 : ZR z s
  · rfl
  · obtain ⟨w, hw, ew⟩ := List.any_eq_true.mp hm1
    exact absurd (List.mem_toFinset.mpr (List.mem_map_of_mem hw)) (by rw [Nat.eq_of_beq_eq_true ew]; exact h)
lemma ZkC {R : List Nat} {Tp T : Nat} {cuts : List ZS} {D : List Zl} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaQ T Tp = true) (hcuts : ∀ x ∈ cuts, Zco true R Tp x) (hD : Zg T D) (hH : Zdr T CP = true)
    {e : Zl} {hs r : List Nat} (h : ZcG T cuts D CH CP e hs = some r) : ZqO T e := by
  classical
  obtain ⟨s, k, m⟩ := e
  unfold ZcG at h
  cases hst : (asc s && !(ZR T s))
  · rw [hst] at h; cases h
  rw [hst] at h; simp only [Bool.cond_true] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hst
  obtain ⟨hasc, hTs⟩ := hst
  obtain ⟨snd, swnd⟩ := Zhd hasc
  have s64 := (ZiA hasc).2
  have allk := ZbP _ hs r h
  have memS : ∀ {A : Sig}, A ∈ (s.map W).toFinset → ∃ a ∈ s, W a = A := by
    intro A hA; exact List.mem_map.mp (List.mem_toFinset.mp hA)
  have kill : ∀ x ∈ Zbs s k m, (x.1.map W).Nodup → ∀ n, ¬ZG (W T) n x.2.1 x.2.2 (x.1.map W).toFinset :=
    fun x hx nd => Zpn hraw hcuts hD hH nd (allk x hx)
  have s64' : ∀ x ∈ s, x < 2 ^ 64 := s64
  intro n run
  cases n with
  | zero =>
    obtain ⟨eq, _⟩ := run
    have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [Zdk (s64 a ha) hT ea] at ha
    rw [Zkh ha] at hTs; exact Bool.noConfusion hTs
  | succ n =>
  rcases run with ⟨eq, _⟩ | ⟨U, A, B, d, hd, hk, hS, hA, hB, hAB, hf, tail⟩ | ⟨U, A, hm, hS, hA, hf, tail⟩
  · have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [Zdk (s64 a ha) hT ea] at ha
    rw [Zkh ha] at hTs; exact Bool.noConfusion hTs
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
        rw [ZfW]; rcases hcase with ⟨ex, ey⟩ | ⟨ex, ey⟩
        · rw [ex, ey]
        · rw [ex, ey, ZnZ hd]
      have hf' : W (nb d x y) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
      let rest := ZaZ y (ZaZ x s)
      let ka := decide (W x ∈ U)
      let kb := decide (W y ∈ U)
      let kid : List Nat × Nat × Nat := (nb d x y :: kept ka x (kept kb y rest), k - 1, m)
      have rest_map : rest.map W = ((s.map W).erase (W x)).erase (W y) := by
        have h1 := ZcH (s64 x hx) s s64'
        have h2 := ZcH (s64 y hy) (ZaZ x s) (fun t ht => s64 t (ZiQ _ _ t ht))
        rw [h1] at h2; exact h2
      have kmem : kid ∈ Zbs s k m := by
        unfold Zbs
        apply List.mem_append_left
        rw [Nat.blt_eq.mpr hk]; simp only [Bool.cond_true]
        refine List.mem_flatMap.mpr ⟨x, hx, List.mem_flatMap.mpr ⟨y, hy, ?_⟩⟩
        rw [Nat.blt_eq.mpr hxy]; simp only [Bool.cond_true]
        unfold Zdo
        refine List.mem_flatMap.mpr ⟨d, by have : d = 0 ∨ d = 1 := by omega
                                           rcases this with rfl | rfl <;> simp, ?_⟩
        have c1 : (Nat.beq (nb d x y) 0 || Nat.beq (nb d x y) full || ZR (nb d x y) s) = false := by
          simp only [Bool.or_eq_false_iff]
          exact ⟨⟨nbeq fun e => zp.1 (by rw [Zeq, e]; rfl), nbeq fun e => zp.2 (by rw [Zeq, e, ZnI])⟩, ZiR hf'⟩
        dsimp only; rw [c1]; simp only [Bool.cond_false]
        exact List.mem_flatMap.mpr ⟨ka, by cases ka <;> simp, List.mem_map.mpr ⟨kb, by cases kb <;> simp, rfl⟩⟩
      have kmap : kid.1.map W = W (nb d x y) :: kept ka (W x) (kept kb (W y) (((s.map W).erase (W x)).erase (W y))) := by
        simp only [kid, List.map_cons, ZcA, ← rest_map]
      have restS : (((s.map W).erase (W x)).erase (W y)).toFinset = (U.erase (W x)).erase (W y) := by
        rw [Zbr (swnd.erase _), Zbr swnd, Seq]
        ext j; simp only [Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
               fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
      have hxy' : W x ≠ W y := fun e => (Nat.ne_of_lt hxy) (Zdk (s64 x hx) (s64 y hy) e)
      have kfin : (kid.1.map W).toFinset = insert (bin d (W a) (W b)) U := by
        rw [kmap, List.toFinset_cons, ZaS, ZaS, restS, Zeq]
        congr 1
        exact ZaL (W x) (W y) U
      have rnd : (((s.map W).erase (W x)).erase (W y)).Nodup := (swnd.erase _).erase _
      have xr : W x ∉ ((s.map W).erase (W x)).erase (W y) := fun h => swnd.not_mem_erase (List.mem_of_mem_erase h)
      have yr : W y ∉ ((s.map W).erase (W x)).erase (W y) := (swnd.erase _).not_mem_erase
      have nd : (kid.1.map W).Nodup := by
        rw [kmap]
        refine List.nodup_cons.mpr ⟨?_, ZaG ka _ _ (ZaG kb _ _ rnd yr) ?_⟩
        · intro hz
          apply hf'
          apply List.mem_toFinset.mpr
          rcases ZaA hz with e | hz
          · rw [e]; exact List.mem_map_of_mem hx
          rcases ZaA hz with e | hz
          · rw [e]; exact List.mem_map_of_mem hy
          · exact List.mem_of_mem_erase (List.mem_of_mem_erase hz)
        · intro hz; rcases ZaA hz with e | hz
          · exact hxy' e
          · exact xr hz
      exact kill kid kmem nd n (kfin ▸ tail)
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · exact key a b ha hb hlt (Or.inl ⟨rfl, rfl⟩)
    · exact key b a hb ha hlt (Or.inr ⟨rfl, rfl⟩)
  · obtain ⟨a, ha, rfl⟩ := memS (hS ▸ Finset.mem_insert_self _ _)
    have Zeq : neg (W a) = W (Nat.xor a full) := ZeA.symm
    have hf' : W (Nat.xor a full) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
    let rest := ZaZ a s
    let ka := decide (W a ∈ U)
    let kid : List Nat × Nat × Nat := (Nat.xor a full :: kept ka a rest, k, m - 1)
    have rest_map : rest.map W = (s.map W).erase (W a) := ZcH (s64 a ha) s s64'
    have kmem : kid ∈ Zbs s k m := by
      unfold Zbs
      apply List.mem_append_right
      rw [Nat.blt_eq.mpr hm]; simp only [Bool.cond_true]
      refine List.mem_flatMap.mpr ⟨a, ha, ?_⟩
      unfold Zdp
      dsimp only; rw [ZiR hf']; simp only [Bool.cond_false]
      exact List.mem_map.mpr ⟨ka, by cases ka <;> simp, rfl⟩
    have kmap : kid.1.map W = W (Nat.xor a full) :: kept ka (W a) ((s.map W).erase (W a)) := by
      simp only [kid, List.map_cons, ZcA, ← rest_map]
    have kfin : (kid.1.map W).toFinset = insert (neg (W a)) U := by
      rw [kmap, List.toFinset_cons, ZaS, Zbr swnd, hS, Zeq]
      congr 1
      rw [Finset.erase_insert_eq_erase]
      exact Zpo (W a) U
    have nd : (kid.1.map W).Nodup := by
      rw [kmap]
      refine List.nodup_cons.mpr ⟨?_, ZaG ka _ _ (swnd.erase _) swnd.not_mem_erase⟩
      intro hz
      apply hf'
      apply List.mem_toFinset.mpr
      rcases ZaA hz with e | hz
      · rw [e]; exact List.mem_map_of_mem ha
      · exact List.mem_of_mem_erase hz
    exact kill kid kmem nd n (kfin ▸ tail)
lemma ZiS {R : List Nat} {Tp T : Nat} {cuts : List ZS} {D : List Zl} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaQ T Tp = true) (hcuts : ∀ x ∈ cuts, Zco true R Tp x) (hD : Zg T D) (hH : Zdr T CP = true) :
    ∀ (D' : List Zl) (hs : List Nat), Zdi T cuts D CH CP D' hs = true → Zg T D'
  | [], _, _ => ZeC T
  | e :: es, hs, h => by
    unfold Zdi at h
    cases hst : ZcG T cuts D CH CP e hs with
    | none => rw [hst] at h; exact Bool.noConfusion h
    | some hs' =>
      rw [hst] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ZkC hT hraw hcuts hD hH hst
      · exact ZiS hT hraw hcuts hD hH es hs' h x hx
lemma ZdQ {l : List Sig} {i : Nat} {x : Sig} (h : l.getD i zero = x) (hx : x ≠ zero) : x ∈ l := by
  rw [List.getD_eq_getElem?_getD] at h
  cases e : l[i]? with
  | none => rw [e] at h; exact absurd h.symm hx
  | some y => rw [e] at h; simp only [Option.getD_some] at h; rw [← h]; exact List.mem_of_getElem? e
lemma ZkD (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper (gv w g)) (hn : gv w g ∉ w) :
    (ZJ g = false ∧ ∃ d a b, d < 2 ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ gv w g = bin d a b) ∨
    (ZJ g = true ∧ ∃ a ∈ w, proper a ∧ gv w g = neg a) := by
  cases hg : ZJ g
  · left
    refine ⟨rfl, ?_⟩
    have e : w.map (nrm false) = w := by
      conv_rhs => rw [← List.map_id w]
      exact List.map_congr_left (fun a _ => ZbS a)
    have r := Zpg false w g h (fun _ => hg)
    rw [e] at r
    rcases r with r | ⟨_, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
    · unfold ZaK represented at r; rw [ZbS] at r
      exact absurd hp (r.resolve_left hn)
    · rw [ZbS] at eq
      exact ⟨d, a, b, by rcases hd with hd | ⟨hd, _⟩; exact hd; exact Bool.noConfusion hd, ha, hb, pa, pb, hab, eq⟩
  · right
    refine ⟨rfl, ?_⟩
    obtain ⟨o, l⟩ := g
    have ho : o = GateOp.not := by cases o <;> simp only [ZJ] at hg <;> first | rfl | exact Bool.noConfusion hg
    subst ho
    cases l with
    | nil => exact absurd hp (by simp only [gv, List.map_nil, List.headD_nil]; exact fun h => h.2 (by decide))
    | cons i l =>
      have hv : gv w ⟨GateOp.not, i :: l⟩ = neg (w.getD i zero) := rfl
      rw [hv] at hp ⊢
      have pa := Zcz hp
      exact ⟨w.getD i zero, ZdQ rfl pa.1, pa, rfl⟩
lemma Zpp {T : Sig} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper T) (hout : T ∈ execute gs w) :
    ∃ n S, ZG T n (gs.countP (fun g => !ZJ g)) (gs.countP ZJ) S ∧ ∀ a ∈ S, a ∈ w := by
  classical
  induction gs generalizing w with
  | nil => exact ⟨0, {T}, ZG.stop' 0 _ _ hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨n, S, run, sub⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha)) hout
    have c1 : (g :: gs).countP (fun g => !ZJ g) = gs.countP (fun g => !ZJ g) + (if ZJ g then 0 else 1) := by
      rw [List.countP_cons]; try (cases ZJ g <;> simp)
    have c2 : (g :: gs).countP ZJ = gs.countP ZJ + (if ZJ g then 1 else 0) := by
      rw [List.countP_cons]; try (cases ZJ g <;> simp)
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
      rcases ZkD w g (legal g (List.mem_cons_self ..)) zp hzw with ⟨hg, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩ | ⟨hg, a, ha, pa, eq⟩
      · rw [hg]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        refine ⟨n + 1, insert a (insert b (S.erase z)), ?_, ?_⟩
        · apply ZG.two' hd pa pb hab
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
        · apply ZG.one' pa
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
lemma ZjA {T p0 p1 p2 p3 : Nat} (hnm : Zkz T p0 p1 p2 p3 = true) (C : Circuit)
    (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) : 2 ≤ C.gates.countP ZJ := by
  classical
  simp only [Zkz, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  have twoNots : 2 ≤ C.gates.countP ZJ := by
    by_contra hlt2
    have hle1 : C.gates.countP ZJ ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ZnU ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP ZJ) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, ZJ g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        ZaH C.gates (Zbg C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (ZbX p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP ZJ = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := Zey C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [ZJ, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        ZaH pre (Zbg pre lgpre hpre) (x p0) (x p1) rfl (ZbX p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        ZaH pre (Zbg pre lgpre hpre) (x p1) (x p2) rfl (ZbX p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        ZaH pre (Zbg pre lgpre hpre) (x p2) (x p3) rfl (ZbX p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [ZbW, ZbW]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [ZbW, ZbW]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := Zbw g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := Zbw g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := Zez l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply ZaH post (Zbg post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := Zbw g hgop hpre01 hv1
        have hstep01 := Zez l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply ZaH post (Zbg post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  exact twoNots
lemma Zem {T Tp V Lf p0 p1 p2 p3 : Nat} {E}
    (hraw : ZaQ T Tp = true) (hnm : Zkz T p0 p1 p2 p3 = true)
    (hB : Zu Tp [0, 1, 2, 3, 4, 5] E = true) (hf : ZN true [0, 1, 2, 3, 4, 5] Tp Lf) (hV : V ≤ Lf + 3)
    (hroot : Zg T [([0, 1, 2, 3, 4, 5].map xN, V - 3, 2)])
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have two := ZjA hnm C legal correct
  have hsum := ZiN C.gates
  have b := ZbT hB
  have hT64 : T < 2 ^ 64 := by simp only [ZaQ, Bool.and_eq_true, Nat.blt_eq] at hraw; exact hraw.1
  have pT : proper (W T) := by
    rcases Zdm hraw with e | e
    · rw [e]; exact b.2.2.2.2.2
    · rw [e]; apply Zcz; rw [Ziw]; exact b.2.2.2.2.2
  have goalEq : (execute C.gates Zab).getD C.output zero = W T := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (Zkg C legal C.output r).trans ((correct (sample r)).trans (ZiL T r).symm)
  obtain ⟨n, S, run, sub⟩ := Zpp C.gates Zab legal pT (ZdQ goalEq pT.1)
  have eqS : S = Zab.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha)
      have hd' : bit r (W T) ≠ bit s (W T) := by
        rcases Zdm hraw with e | e
        · rwa [e]
        · rw [e, Zak, Zak]; intro h'; exact hd (by simpa only [Bool.not_inj_iff] using h')
      obtain ⟨v, hv, hne⟩ := run.diff r s hd'
      by_cases veq : v = a
      · exact veq ▸ hv
      · exact absurd (iso v (sub v hv) veq) hne
  rw [eqS] at run
  by_cases m3 : 3 ≤ C.gates.countP ZJ
  · have nc : ¬Zz (Zj id (observe (W T))) := Zbe pT
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract id nc (ZF.start (u := true) (roots := Zab.map observe))
      (fun s hs => Or.inl (List.mem_map_of_mem (List.mem_toFinset.mp hs)))
    have := hf q nx r2 (Zhh hraw id hT)
    omega
  · have m2 : C.gates.countP ZJ = 2 := by omega
    rw [m2] at run
    have run' := run.mono (k' := V - 3) (m' := 2) (by omega) (Nat.le_refl _)
    have e : (([0, 1, 2, 3, 4, 5].map xN).map W).toFinset = Zab.toFinset := by
      simp only [Zab, Zai, List.map_map]; rfl
    exact hroot _ (List.mem_singleton_self _) n (by rw [e]; exact run')
noncomputable def Zge (p : Nat → Bool) (l : List Nat) : Bool := List.rec true (fun h _ r => p h && r) l
lemma Zds (p : Nat → Bool) : ∀ l, Zge p l = l.all p
  | [] => rfl
  | h :: t => by show (p h && Zge p t) = _; rw [Zds p t]; rfl
noncomputable def Zeh (z : Nat) (l : List Nat) : Bool := List.rec false (fun x _ r => Nat.beq x z || r) l
lemma Zcv (z : Nat) : ∀ l, Zeh z l = ZR z l
  | [] => rfl
  | h :: t => by show (Nat.beq h z || Zeh z t) = _; rw [Zcv z t]; unfold ZR; rfl
noncomputable def Zcq {α : Type} (l : List α) : Nat := List.rec 0 (fun _ _ r => r + 1) l
lemma Zdt {α : Type} : ∀ l : List α, Zcq l = l.length
  | [] => rfl
  | _ :: t => by show Zcq t + 1 = _; rw [Zdt t]; rfl
noncomputable def ZiT {α : Type} (l : List α) : Nat → Option α :=
  List.rec (motive := fun _ => Nat → Option α) (fun _ => none) (fun x _ r n => bif Nat.beq n 0 then some x else r (n - 1)) l
lemma Zki {α : Type} : ∀ (l : List α) (n : Nat), ZiT l n = nth l n
  | [], _ => rfl
  | x :: t, 0 => rfl
  | x :: t, n + 1 => by
    show (bif Nat.beq (n + 1) 0 then some x else ZiT t (n + 1 - 1)) = _
    rw [show Nat.beq (n + 1) 0 = false from rfl, Nat.add_sub_cancel, Zki t n]; rfl
abbrev ZbQ := List (List Nat × Nat × Nat)
noncomputable def Zgf (l1 l2 : ZbQ) : ZbQ := List.rec l2 (fun h _ r => h :: r) l1
lemma Zdu (l2 : ZbQ) : ∀ l1, Zgf l1 l2 = l1 ++ l2
  | [] => rfl
  | h :: t => by show h :: Zgf t l2 = _; rw [Zdu l2 t]; rfl
noncomputable def fmR (f : Nat → ZbQ) (l : List Nat) : ZbQ := List.rec [] (fun h _ r => Zgf (f h) r) l
lemma Zoa (f : Nat → ZbQ) : ∀ l, fmR f l = l.flatMap f
  | [] => rfl
  | h :: t => by show Zgf (f h) (fmR f t) = _; rw [Zdu, Zoa f t, List.flatMap_cons]
noncomputable def ZiU (w : Nat) (l : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun x xs r => bif Nat.beq x w then xs else x :: r) l
lemma Zkj (w : Nat) : ∀ l, ZiU w l = ZaZ w l
  | [] => rfl
  | x :: t => by show (bif Nat.beq x w then t else x :: ZiU w t) = _; rw [Zkj w t]; rfl
noncomputable def Zpq (s : List Nat) (k m a b : Nat) (rest : List Nat) : ZbQ :=
  Zgf (let z := Nat.land a b
    bif Nat.beq z 0 || Nat.beq z full || Zeh z s then [] else
    [(z :: a :: b :: rest, k - 1, m), (z :: a :: rest, k - 1, m), (z :: b :: rest, k - 1, m), (z :: rest, k - 1, m)])
   (let z := Nat.lor a b
    bif Nat.beq z 0 || Nat.beq z full || Zeh z s then [] else
    [(z :: a :: b :: rest, k - 1, m), (z :: a :: rest, k - 1, m), (z :: b :: rest, k - 1, m), (z :: rest, k - 1, m)])
lemma ZrH (s : List Nat) (k m a b : Nat) (rest : List Nat) : Zpq s k m a b rest = Zdo s k m a b rest := by
  unfold Zpq Zdo
  have e10 : Nat.beq 1 0 = false := rfl
  simp only [e10, Zdu, Zcv, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, nb, kept, List.append_nil,
    Nat.beq_refl, Bool.false_eq_true, cond_true, cond_false, ite_true, ite_false, List.cons_append, List.nil_append]
noncomputable def Zpr (s : List Nat) (k m a : Nat) (rest : List Nat) : ZbQ :=
  let z := Nat.xor a full
  bif Zeh z s then [] else [(z :: a :: rest, k, m - 1), (z :: rest, k, m - 1)]
lemma ZrI (s : List Nat) (k m a : Nat) (rest : List Nat) : Zpr s k m a rest = Zdp s k m a rest := by
  unfold Zpr Zdp
  simp only [Zcv, List.map_cons, List.map_nil, kept, ite_true, Bool.false_eq_true, ite_false]
noncomputable def ZkE (s : List Nat) (k m : Nat) : ZbQ :=
  Zgf (bif Nat.blt 0 k then fmR (fun a => fmR (fun b =>
      bif Nat.blt a b then Zpq s k m a b (ZiU b (ZiU a s)) else []) s) s else [])
  (bif Nat.blt 0 m then fmR (fun a => Zpr s k m a (ZiU a s)) s else [])
lemma Zps (s : List Nat) (k m : Nat) : ZkE s k m = Zbs s k m := by
  unfold ZkE Zbs
  simp only [Zdu, Zoa, Zkj, ZrH, ZrI]
noncomputable def Zpt (p : Nat → Bool) (l : List Nat) : Bool := List.rec false (fun h _ r => p h || r) l
lemma Zkk (p : Nat → Bool) : ∀ l, Zpt p l = l.any p
  | [] => rfl
  | h :: t => by show (p h || Zpt p t) = _; rw [Zkk p t]; rfl
noncomputable def ZhP (CP : List Nat) (kid : List Nat) (m : Nat) : Bool :=
  Zpt (fun c => bif Nat.blt c 4096 then
      (bif Nat.beq m 0 then Zge (fun e => !(tbP e (c / 64)) || tbP e (c % 64)) kid else Zge (fun e => !(xor (tbP e (c / 64)) (tbP e (c % 64)))) kid)
    else Nat.ble m 1 && Zge (fun e => (!(tbP e ((c - 4096) % 64)) || tbP e ((c - 4096) / 64 % 64)) &&
      (!(tbP e ((c - 4096) / 64 % 64)) || tbP e ((c - 4096) / 4096 % 64)) &&
      (!(tbP e ((c - 4096) / 4096 % 64)) || tbP e ((c - 4096) / 262144 % 64))) kid) CP
lemma ZrJ (x y : Bool) : (!(xor x y)) = (x == y) := by cases x <;> cases y <;> rfl
lemma ZiV (T : Nat) (CP kid : List Nat) (m : Nat) : ZhP CP kid m = Zdq T CP kid m := by
  unfold ZhP Zdq ZhO ZeB; rw [Zkk]; congr 1; funext c
  cases Nat.blt c 4096
  · simp only [Bool.cond_false, Zds]
  · cases Nat.beq m 0 <;> simp only [Bool.cond_true, Bool.cond_false, Zds, ZrJ]
noncomputable def avR (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ r => (Nat.beq x m || (u && Nat.beq x (Nat.xor d m))) || r) P
lemma Zob (u : Bool) (d : Nat) (m : Nat) : ∀ P, avR u d P m = avD u d P m
  | [] => rfl
  | x :: t => by
    show ((Nat.beq x m || (u && Nat.beq x (Nat.xor d m))) || avR u d t m) = _
    rw [Zob u d m t]; unfold avD; rfl
noncomputable def ZhQ (u : Bool) (d : Nat) (P : List Nat) (l : List Nat) : Nat → Option Nat :=
  List.rec (motive := fun _ => Nat → Option Nat) (fun acc => some acc) (fun v _ r acc =>
    bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then r (Nat.add acc 1)
    else bif avR u d P (Nat.land v d) then r acc else none) l
lemma Zei (u : Bool) (d : Nat) (P : List Nat) : ∀ (l : List Nat) (acc : Nat), ZhQ u d P l acc = Zap u d P l acc
  | [], _ => rfl
  | v :: vs, acc => by
    show (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then ZhQ u d P vs (Nat.add acc 1)
      else bif avR u d P (Nat.land v d) then ZhQ u d P vs acc else none) = _
    rw [Zap, Zob, Zei u d P vs, Zei u d P vs]
    cases (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) <;> cases avD u d P (Nat.land v d) <;> rfl
noncomputable def ZiW (k : Nat) (l : List Nat) (c : ZS) : Bool :=
  match ZhQ true c.1 c.2.2.2 l 0 with
  | none => false
  | some s0 => Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s0)
lemma Zoc (k : Nat) (l : List Nat) (c : ZS) : ZiW k l c = ZbO k l c := by
  unfold ZiW ZbO; rw [Zei]
noncomputable def ZhR (T : Nat) (cuts : List ZS) (D : List Zl) (CH : List Nat) (kid : List Nat) (k m h : Nat) : Bool :=
  bif Nat.blt h (Zcq cuts) then (match ZiT cuts h with | some c => ZiW k kid c | none => false) else
  let h1 := h - Zcq cuts
  bif Nat.blt h1 (Zcq D) then (match ZiT D h1 with
    | some e => Nat.ble k e.2.1 && Nat.ble m e.2.2 && Nat.beq (Zcq e.1) (Zcq kid) && Zge (fun x => Zeh x e.1) kid
    | none => false) else
  let h2 := h1 - Zcq D
  bif Nat.blt h2 4096 then Zdn T m (h2 / 64) (h2 % 64) kid else
  match ZiT CH (h2 - 4096) with
  | some c => Zcu T m c kid
  | none => false
lemma Zpu (T : Nat) (cuts : List ZS) (D : List Zl) (CH : List Nat) (kid : List Nat) (k m h : Nat) :
    ZhR T cuts D CH kid k m h = Zbh T cuts D CH kid k m h := by
  unfold ZhR Zbh; simp only [Zdt, Zki, Zds, Zcv, Zoc]
noncomputable def ZeD (T : Nat) (cuts : List ZS) (D : List Zl) (CH CP : List Nat) (ks : ZbQ) : List Nat → Option (List Nat) :=
  List.rec (motive := fun _ => List Nat → Option (List Nat)) (fun hs => some hs) (fun x _ r hs =>
    bif Nat.blt (x.2.1 + 1) (Zcq x.1) || ZhP CP x.1 x.2.2 then r hs else
    match hs with
    | [] => none
    | h :: hs' => bif ZhR T cuts D CH x.1 x.2.1 x.2.2 h then r hs' else none) ks
lemma Zda (T : Nat) (cuts : List ZS) (D : List Zl) (CH CP : List Nat) :
    ∀ (ks : ZbQ) (hs : List Nat), ZeD T cuts D CH CP ks hs = Zaq T cuts D CH CP ks hs
  | [], _ => rfl
  | (kid, k, m) :: ks, hs => by
    show (bif Nat.blt (k + 1) (Zcq kid) || ZhP CP kid m then ZeD T cuts D CH CP ks hs else
      match hs with
      | [] => none
      | h :: hs' => bif ZhR T cuts D CH kid k m h then ZeD T cuts D CH CP ks hs' else none) = _
    cases hs with
    | nil => rw [Zaq.eq_2, Zdt, ZiV T]; simp only [Zda T cuts D CH CP ks]
    | cons h hs' => rw [Zaq.eq_3, Zdt, ZiV T]; simp only [Zpu, Zda T cuts D CH CP ks]
noncomputable def stR (T : Nat) (cuts : List ZS) (D : List Zl) (CH CP : List Nat) (e : Zl) (hs : List Nat) : Option (List Nat) :=
  bif asc e.1 && !(Zeh T e.1) then ZeD T cuts D CH CP (ZkE e.1 e.2.1 e.2.2) hs else none
noncomputable def ZeE (T : Nat) (cuts : List ZS) (D : List Zl) (CH CP : List Nat) (D' : List Zl) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => true) (fun e _ r hs =>
    match stR T cuts D CH CP e hs with
    | none => false
    | some hs' => r hs') D'
lemma ZiX (T : Nat) (cuts : List ZS) (D : List Zl) (CH CP : List Nat) :
    ∀ (D' : List Zl) (hs : List Nat), ZeE T cuts D CH CP D' hs = Zdi T cuts D CH CP D' hs
  | [], _ => rfl
  | e :: es, hs => by
    have hst : stR T cuts D CH CP e hs = ZcG T cuts D CH CP e hs := by
      unfold stR ZcG; rw [Zcv, Zps, Zda]
    show (match stR T cuts D CH CP e hs with
      | none => false
      | some hs' => ZeE T cuts D CH CP es hs') = _
    rw [hst, Zdi]
    cases ZcG T cuts D CH CP e hs with
    | none => rfl
    | some hs' => exact ZiX T cuts D CH CP es hs'
lemma ZiY {R : List Nat} {Tp T : Nat} {cuts : List ZS} {D : List Zl} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaQ T Tp = true) (hcuts : ∀ x ∈ cuts, Zco true R Tp x) (hD : Zg T D) (hH : Zdr T CP = true)
    (D' : List Zl) (hs : List Nat) (h : ZeE T cuts D CH CP D' hs = true) : Zg T D' :=
  ZiS hT hraw hcuts hD hH D' hs (by rw [← ZiX]; exact h)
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

def Zej : Nat := 7378697629483820646
def ZiZ : List Nat := [0,1]
def Zwc : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
lemma ZW : Zu Zej ZiZ Zwc = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zwd : List ZA := []
lemma ZrK : ∀ p ∈ Zwd, Za true ZiZ Zej p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZAK : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZkF : ZH := (ZAK.map (ZK true Zwd),[],[[]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzj : ZE true ZiZ Zej ZkF := Zx (Zs ZrK (by decide +kernel)) (by decide +kernel)
def Zzk : List Nat := [2,4]
def Zzl : List Nat := [1,8]
def Zwe := Zd ZkF.cuts
def Zwf := Zd (ZkF.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwg : ZD true ZiZ Zej Zwc ZkF 0 0 3 2 2 4 5 15 Zzk Zzl Zwe Zwf := Zt ZW Zzj (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAL : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zja : List (List Nat) := [[w2,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwh : Zp true Zej 2 Zja := Zf (nl := 0) (nx := []) (Zb ZAL 0 []) Zwg (Zq true Zej 1) rfl rfl (by decide +kernel)
def ZBX := Zd Zja
set_option maxRecDepth 16384 in
lemma ZBY : 1 = Zja.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZZ : ZN true ZiZ Zej 3 := Zr ZW Zwh (by decide +kernel)

def Zbi : Nat := 1591483802437686806
def Zdb : List Nat := [0,1,2]
def Zwi : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
lemma Zcr : Zu Zbi Zdb Zwi = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zwj : Za true Zdb Zbi (51,3,[0,2],false) := Ze (w := 0) Zcr ZW ZZ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zwk : Za true Zdb Zbi (15,3,[0,1],false) := Ze (w := 0) Zcr ZW ZZ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zwl : Za true Zdb Zbi (85,3,[1,2],false) := Ze (w := 0) Zcr ZW ZZ (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zpv : List ZA := [(51,3,[0,2],false),(15,3,[0,1],false),(85,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrL : ∀ p ∈ Zpv, Za true Zdb Zbi p := by
  intro p hp
  simp only [Zpv, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Zwj
  · exact Zwk
  · exact Zwl
set_option maxRecDepth 16384 in
def ZAM : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
def ZkG : ZH := (ZAM.map (ZK true Zpv),[],[[]],[1,2,4],[0,3,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzm : ZE true Zdb Zbi ZkG := Zx (Zs ZrL (by decide +kernel)) (by decide +kernel)
def Zzn : List Nat := [2,4,16]
def Zzo : List Nat := [1,8,32,64,128]
def Zwm := Zd ZkG.cuts
def Zwn := Zd (ZkG.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZeF : ZD true Zdb Zbi Zwi ZkG 3 3 31 3 5 32 1057 32767 Zzn Zzo Zwm Zwn := Zt Zcr Zzm (by decide +kernel)
set_option maxRecDepth 16384 in
def ZkH : List (List Nat) := [[1,2,0,3,5,4,6,7,8,9]]
set_option maxRecDepth 16384 in
def Zjb : List (List Nat) := [[w21,w71,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwo : Zp true Zbi 2 Zjb := Zf (nl := 0) (nx := []) (Zb ZkH 3 [512]) ZeF (Zq true Zbi 1) rfl rfl (by decide +kernel)
def Zwp := Zd Zjb
set_option maxRecDepth 16384 in
lemma Zwq : 1 = Zjb.length := rfl
set_option maxRecDepth 16384 in
def Zjc : List (List Nat) := [[w2,w0,w5,0xfefefefefefefefe],[w2,w0,w71,w55],[w2,w21,w5,w55],[w0,w21,w5,w71],[w189,w2,w0,w5],[w190,w2,w0,w5],[0x5454545454545454,w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwr : Zp true Zbi 3 Zjc := Zf (nl := 1) (nx := Zwp) (Zb ZkH 12 [0x2300132213]) ZeF Zwo Zwq rfl (by decide +kernel)
def Zws := Zd Zjc
set_option maxRecDepth 16384 in
lemma Zwt : 7 = Zjc.length := rfl
set_option maxRecDepth 16384 in
def Zjd : List (List Nat) := [[w2,w0,w21,w5],[w2,w0,w5,w71],[w2,w0,w5,w55]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwu : Zp true Zbi 4 Zjd := Zf (nl := 7) (nx := Zws) (Zb ZkH 39 [0x730240e160e21e1,0x4118232050e02e16,0x21e01e29131052]) ZeF Zwr Zwt rfl (by decide +kernel)
def Zwv := Zd Zjd
set_option maxRecDepth 16384 in
lemma Zww : 3 = Zjd.length := rfl
set_option maxRecDepth 16384 in
def Zje : List (List Nat) := [[w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwx : Zp true Zbi 5 Zje := Zf (nl := 3) (nx := Zwv) (Zb ZkH 12 [0x24001502132]) ZeF Zwu Zww rfl (by decide +kernel)
def ZBZ := Zd Zje
set_option maxRecDepth 16384 in
lemma ZCa : 1 = Zje.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zjf : ZN true Zdb Zbi 6 := Zr Zcr Zwx (by decide +kernel)

def Zdc : Nat := 88947449870942524
def Zgg : List Nat := [0,1,2,3]
def Zwy : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
lemma ZkI : Zu Zdc Zgg Zwy = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zwz : Za true Zgg Zdc (21845,6,[1,2,3],false) := Ze (w := 0) ZkI Zcr Zjf (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zpw : List ZA := [(21845,6,[1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrM : ∀ p ∈ Zpw, Za true Zgg Zdc p := by
  intro p hp
  simp only [Zpw, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zwz
set_option maxRecDepth 16384 in
def ZAN : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZkJ : ZH := (ZAN.map (ZK true Zpw),[],[[]],[2,3,4,5,8],[0,1,6,7,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzp : ZE true Zgg Zdc ZkJ := Zx (Zs ZrM (by decide +kernel)) (by decide +kernel)
def Zzq : List Nat := [4,8,16,32,256]
def Zzr : List Nat := [1,2,64,128,512,1024,2048,4096,8192,16384,32768]
def ZwA := Zd ZkJ.cuts
def ZwB := Zd (ZkJ.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwC : ZD true Zgg Zdc Zwy ZkJ 1 1 2047 5 11 2048 17600780175361 36028797018963967 Zzq Zzr ZwA ZwB := Zt ZkI Zzp (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAO : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zjg : List (List Nat) := [[w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwD : Zp true Zdc 6 Zjg := Zf (nl := 0) (nx := []) (Zb ZAO 2 [53216]) ZwC (Zq true Zdc 5) rfl rfl (by decide +kernel)
def ZCb := Zd Zjg
set_option maxRecDepth 16384 in
lemma ZCc : 1 = Zjg.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAP : ZN true Zgg Zdc 7 := Zr ZkI ZwD (by decide +kernel)

def Zdd : Nat := 161006143437275708
def Zgh : List Nat := [0,1,2,3]
def ZwE : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
lemma Zjh : Zu Zdd Zgh ZwE = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZwF : Za true Zgh Zdd (43690,6,[1,2,3],false) := Ze (w := 1) Zjh Zcr Zjf (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zpx : List ZA := [(43690,6,[1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrN : ∀ p ∈ Zpx, Za true Zgh Zdd p := by
  intro p hp
  simp only [Zpx, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZwF
set_option maxRecDepth 16384 in
def ZAQ : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZkK : ZH := (ZAQ.map (ZK true Zpx),[],[[]],[2,3,4,5,9],[0,1,6,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzs : ZE true Zgh Zdd ZkK := Zx (Zs ZrN (by decide +kernel)) (by decide +kernel)
def Zzt : List Nat := [4,8,16,32,512]
def Zzu : List Nat := [1,2,64,128,256,1024,2048,4096,8192,16384,32768]
def ZwG := Zd ZkK.cuts
def ZwH := Zd (ZkK.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwI : ZD true Zgh Zdd ZwE ZkK 1 1 2047 5 11 2048 17600780175361 36028797018963967 Zzt Zzu ZwG ZwH := Zt Zjh Zzs (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAR : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zji : List (List Nat) := [[w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwJ : Zp true Zdd 6 Zji := Zf (nl := 0) (nx := []) (Zb ZAR 2 [53216]) ZwI (Zq true Zdd 5) rfl rfl (by decide +kernel)
def ZCd := Zd Zji
set_option maxRecDepth 16384 in
lemma ZCe : 1 = Zji.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwK : ZN true Zgh Zdd 7 := Zr Zjh ZwJ (by decide +kernel)

def Zde : Nat := 13599952493558414524
def Zgi : List Nat := [0,1,2]
def ZwL : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
lemma ZkL : Zu Zde Zgi ZwL = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZwM : Za true Zgi Zde (85,3,[1,2],false) := Ze (w := 0) ZkL ZW ZZ (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zpy : List ZA := [(85,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrO : ∀ p ∈ Zpy, Za true Zgi Zde p := by
  intro p hp
  simp only [Zpy, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZwM
set_option maxRecDepth 16384 in
def ZAS : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZkM : ZH := (ZAS.map (ZK true Zpy),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzv : ZE true Zgi Zde ZkM := Zx (Zs ZrO (by decide +kernel)) (by decide +kernel)
def Zzw : List Nat := [4,8,16,32,128]
def Zzx : List Nat := [1,2,64]
def ZwN := Zd ZkM.cuts
def ZwO := Zd (ZkM.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwP : ZD true Zgi Zde ZwL ZkM 1 1 7 5 3 8 4681 32767 Zzw Zzx ZwN ZwO := Zt ZkL Zzv (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAT : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zjj : List (List Nat) := [[w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwQ : Zp true Zde 3 Zjj := Zf (nl := 0) (nx := []) (Zb ZAT 2 [480]) ZwP (Zq true Zde 2) rfl rfl (by decide +kernel)
def ZCf := Zd Zjj
set_option maxRecDepth 16384 in
lemma ZCg : 1 = Zjj.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAU : ZN true Zgi Zde 4 := Zr ZkL ZwQ (by decide +kernel)

def Zek : Nat := 12442509728149187756
def Zjk : List Nat := [0,1,2]
def ZwR : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
lemma Zbx : Zu Zek Zjk ZwR = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZwS : List ZA := []
lemma ZrP : ∀ p ∈ ZwS, Za true Zjk Zek p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZAV : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZkN : ZH := (ZAV.map (ZK true ZwS),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzy : ZE true Zjk Zek ZkN := Zx (Zs ZrP (by decide +kernel)) (by decide +kernel)
def Zzz : List Nat := [4,8,32,128]
def ZzA : List Nat := [1,2,16,64]
def ZwT := Zd ZkN.cuts
def ZwU := Zd (ZkN.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwV : ZD true Zjk Zek ZwR ZkN 0 0 15 4 4 16 4369 65535 Zzz ZzA ZwT ZwU := Zt Zbx Zzy (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAW : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zjl : List (List Nat) := [[w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwW : Zp true Zek 2 Zjl := Zf (nl := 0) (nx := []) (Zb ZAW 0 []) ZwV (Zq true Zek 1) rfl rfl (by decide +kernel)
def ZCh := Zd Zjl
set_option maxRecDepth 16384 in
lemma ZCi : 1 = Zjl.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zcs : ZN true Zjk Zek 3 := Zr Zbx ZwW (by decide +kernel)

def Zby : Nat := 1934888513964743386
def ZcI : List Nat := [0,1,2,3]
def ZwX : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
lemma Zdf : Zu Zby ZcI ZwX = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZwY : Za true ZcI Zby (255,4,[1,0,2],false) := Ze (w := 0) Zdf ZkL ZAU (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZwZ : Za true ZcI Zby (51,3,[0,2],false) := Ze (w := 0) Zdf ZW ZZ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zxa : Za true ZcI Zby (61680,3,[3,0,1],true) := Ze (w := 4) Zdf Zbx Zcs (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zxb : Za true ZcI Zby (13056,3,[0,2],false) := Ze (w := 8) Zdf ZW ZZ (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zpz : List ZA := [(255,4,[1,0,2],false),(51,3,[0,2],false),(61680,3,[3,0,1],true),(13056,3,[0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrQ : ∀ p ∈ Zpz, Za true ZcI Zby p := by
  intro p hp
  simp only [Zpz, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ZwY
  · exact ZwZ
  · exact Zxa
  · exact Zxb
set_option maxRecDepth 16384 in
def ZAX : List (Nat × List (Nat × Nat × Nat)) := [(0,[(3,0,2)]),(1,[]),(2,[]),(3,[])]
set_option maxRecDepth 16384 in
def ZkO : ZH := (ZAX.map (ZK true Zpz),[],[[]],[1,3,4,6,7,9,11,12],[0,2,5,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzB : ZE true ZcI Zby ZkO := Zx (Zs ZrQ (by decide +kernel)) (by decide +kernel)
def ZzC : List Nat := [2,8,16,64,128,512,2048,4096]
def ZzD : List Nat := [1,4,32,256,1024,8192,16384,32768]
def Zxc := Zd ZkO.cuts
def Zxd := Zd (ZkO.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zod : ZD true ZcI Zby ZwX ZkO 4 4 255 8 8 256 72340172838076673 18446744073709551615 ZzC ZzD Zxc Zxd := Zt Zdf ZzB (by decide +kernel)
set_option maxRecDepth 16384 in
def Zxe : List (List Nat) := [[1,3,2,0,6,5,4]]
set_option maxRecDepth 16384 in
def Zjm : List (List Nat) := [[w100,w2,w5,w3],[w120,w2,w0,w5,w3],[w43,w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxf : Zp true Zby 4 Zjm := Zf (nl := 0) (nx := []) (Zb Zxe 5 [0x2330e1]) Zod (Zq true Zby 3) rfl rfl (by decide +kernel)
def Zxg := Zd Zjm
set_option maxRecDepth 16384 in
lemma Zxh : 3 = Zjm.length := rfl
set_option maxRecDepth 16384 in
def Zjn : List (List Nat) := [[w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxi : Zp true Zby 5 Zjn := Zf (nl := 3) (nx := Zxg) (Zb Zxe 13 [0x117e066e052241e0]) Zod Zxf Zxh rfl (by decide +kernel)
def ZCj := Zd Zjn
set_option maxRecDepth 16384 in
lemma ZCk : 1 = Zjn.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxj : ZN true ZcI Zby 6 := Zr Zdf Zxi (by decide +kernel)

def Zdg : Nat := 1880844493789993498
def Zgj : List Nat := [0,1,2]
def Zxk : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
lemma Zjo : Zu Zdg Zgj Zxk = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zxl : Za true Zgj Zdg (51,3,[0,2],false) := Ze (w := 0) Zjo ZW ZZ (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZpA : List ZA := [(51,3,[0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrR : ∀ p ∈ ZpA, Za true Zgj Zdg p := by
  intro p hp
  simp only [ZpA, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zxl
set_option maxRecDepth 16384 in
def ZAY : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZkP : ZH := (ZAY.map (ZK true ZpA),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzE : ZE true Zgj Zdg ZkP := Zx (Zs ZrR (by decide +kernel)) (by decide +kernel)
def ZzF : List Nat := [2,8,16]
def ZzG : List Nat := [1,4,32,64,128]
def Zxm := Zd ZkP.cuts
def Zxn := Zd (ZkP.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxo : ZD true Zgj Zdg Zxk ZkP 1 1 31 3 5 32 1057 32767 ZzF ZzG Zxm Zxn := Zt Zjo ZzE (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAZ : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zjp : List (List Nat) := [[w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxp : Zp true Zdg 3 Zjp := Zf (nl := 0) (nx := []) (Zb ZAZ 2 [480]) Zxo (Zq true Zdg 2) rfl rfl (by decide +kernel)
def ZCl := Zd Zjp
set_option maxRecDepth 16384 in
lemma ZCm : 1 = Zjp.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxq : ZN true Zgj Zdg 4 := Zr Zjo Zxp (by decide +kernel)

def Zdh : Nat := 3182967604875373612
def Zgk : List Nat := [0,1,2]
def Zxr : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
lemma ZaM : Zu Zdh Zgk Zxr = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zxs : Za true Zgk Zdh (170,3,[1,2],false) := Ze (w := 1) ZaM ZW ZZ (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZpB : List ZA := [(170,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrS : ∀ p ∈ ZpB, Za true Zgk Zdh p := by
  intro p hp
  simp only [ZpB, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zxs
set_option maxRecDepth 16384 in
def ZBa : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZkQ : ZH := (ZBa.map (ZK true ZpB),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzH : ZE true Zgk Zdh ZkQ := Zx (Zs ZrS (by decide +kernel)) (by decide +kernel)
def ZzI : List Nat := [4,8,32]
def ZzJ : List Nat := [1,2,16,64,128]
def Zxt := Zd ZkQ.cuts
def Zxu := Zd (ZkQ.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxv : ZD true Zgk Zdh Zxr ZkQ 1 1 31 3 5 32 1057 32767 ZzI ZzJ Zxt Zxu := Zt ZaM ZzH (by decide +kernel)
set_option maxRecDepth 16384 in
def ZBb : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zjq : List (List Nat) := [[w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxw : Zp true Zdh 3 Zjq := Zf (nl := 0) (nx := []) (Zb ZBb 2 [480]) Zxv (Zq true Zdh 2) rfl rfl (by decide +kernel)
def ZCn := Zd Zjq
set_option maxRecDepth 16384 in
lemma ZCo : 1 = Zjq.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zbj : ZN true Zgk Zdh 4 := Zr ZaM Zxw (by decide +kernel)

def ZaN : Nat := 1932073721247308496
def Zbz : List Nat := [0,1,2,3]
def Zxx : List (Nat × Nat × Nat) := [(0,4,5),(1,5,7),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
lemma ZbR : Zu ZaN Zbz Zxx = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zxy : Za true Zbz ZaN (65280,4,[0,1,2],false) := Ze (w := 8) ZbR Zjo Zxq (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zxz : Za true Zbz ZaN (13107,4,[3,2,0],false) := Ze (w := 0) ZbR ZaM Zbj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZxA : Za true Zbz ZaN (43690,4,[1,3,2],false) := Ze (w := 1) ZbR ZaM Zbj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZxB : Za true Zbz ZaN (52428,4,[0,2,3],false) := Ze (w := 2) ZbR ZaM Zbj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZxC : Za true Zbz ZaN (61680,3,[3,0,1],true) := Ze (w := 4) ZbR Zbx Zcs (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZxD : Za true Zbz ZaN (34952,3,[2,3],false) := Ze (w := 3) ZbR ZW ZZ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZxE : Za true Zbz ZaN (13056,3,[0,2],false) := Ze (w := 8) ZbR ZW ZZ (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZpC : List ZA := [(65280,4,[0,1,2],false),(13107,4,[3,2,0],false),(43690,4,[1,3,2],false),(52428,4,[0,2,3],false),(61680,3,[3,0,1],true),(34952,3,[2,3],false),(13056,3,[0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrT : ∀ p ∈ ZpC, Za true Zbz ZaN p := by
  intro p hp
  simp only [ZpC, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Zxy
  · exact Zxz
  · exact ZxA
  · exact ZxB
  · exact ZxC
  · exact ZxD
  · exact ZxE
set_option maxRecDepth 16384 in
def ZBc : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,1,2)]),(1,[]),(2,[]),(0,[]),(3,[]),(4,[]),(5,[]),(6,[])]
set_option maxRecDepth 16384 in
def ZkR : ZH := (ZBc.map (ZK true ZpC),[],[[]],[4,6,7,9,11,12],[0,1,2,3,5,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzK : ZE true Zbz ZaN ZkR := Zx (Zs ZrT (by decide +kernel)) (by decide +kernel)
def ZzL : List Nat := [16,64,128,512,2048,4096]
def ZzM : List Nat := [1,2,4,8,32,256,1024,8192,16384,32768]
def ZxF := Zd ZkR.cuts
def ZxG := Zd (ZkR.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zjr : ZD true Zbz ZaN Zxx ZkR 8 8 1023 6 10 1024 1127000493261825 1152921504606846975 ZzL ZzM ZxF ZxG := Zt ZbR ZzK (by decide +kernel)
set_option maxRecDepth 16384 in
def ZpD : List (List Nat) := [[7,6,5,2,4,1,0,8,9,10,11,12,14,13,17,16],[15,3]]
set_option maxRecDepth 16384 in
def Zjs : List (List Nat) := [[0xa000a000a000a000,w2,w0,w5,w3],[w100,w2,w6,w5,w3],[w43,w149,w0,w5,w3],[w43,w2,w28,w5,w3],[w149,w2,w0,w6,w5],[0xaaa0aaa0aaa0aaa,w2,w0,w5,w3],[0x50f050f050f050f0,w2,w0,w5,w3],[0x5f005f005f005f00,w2,w0,w5,w3],[0xa0aaa0aaa0aaa0aa,w2,w0,w5,w3],[w2,w0,w5,0xf500f500f500f500,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxH : Zp true ZaN 4 Zjs := Zf (nl := 0) (nx := []) (Zb ZpD 6 [0x453654]) Zjr (Zq true ZaN 3) rfl rfl (by decide +kernel)
def ZxI := Zd Zjs
set_option maxRecDepth 16384 in
lemma ZxJ : 10 = Zjs.length := rfl
set_option maxRecDepth 16384 in
def Zjt : List (List Nat) := [[w191,w2,w0,w5,w3],[w101,w2,w0,w5,w3],[w100,w2,w5,w3],[w43,w2,w0,w5,w3],[w149,w2,w0,w5,w3],[w2,w28,w5,w3],[w2,w0,w6,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxK : Zp true ZaN 5 Zjt := Zf (nl := 10) (nx := ZxI) (Zb ZpD 109 [0x113b660e25523e12,0xe4224b330e23322,0x3e400e20020022e0,0x6673e10e2008be15,0x1e10e01a3932335b,0x60e391e11b2270e0,0x122a3e56b0b0e103,0xe00b32b375e043e0,0x2000e20083]) Zjr ZxH ZxJ rfl (by decide +kernel)
def ZxL := Zd Zjt
set_option maxRecDepth 16384 in
lemma ZxM : 7 = Zjt.length := rfl
set_option maxRecDepth 16384 in
def Zju : List (List Nat) := [[w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxN : Zp true ZaN 6 Zju := Zf (nl := 7) (nx := ZxL) (Zb ZpD 22 [0x42b53000b373a1e1,0x8001b1e0945]) Zjr ZxK ZxM rfl (by decide +kernel)
def ZCp := Zd Zju
set_option maxRecDepth 16384 in
lemma ZCq : 1 = Zju.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxO : ZN true Zbz ZaN 7 := Zr ZbR ZxN (by decide +kernel)

def ZbY : Nat := 263464598351905704
def Zdv : List Nat := [0,1,2,3]
def ZqP : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
lemma ZhS : Zu ZbY Zdv ZqP = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZrU : Za true Zdv ZbY (3855,4,[0,3,1],false) := Ze (w := 0) ZhS ZaM Zbj (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZkS : List ZA := [(3855,4,[0,3,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpE : ∀ p ∈ ZkS, Za true Zdv ZbY p := by
  intro p hp
  simp only [ZkS, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZrU
set_option maxRecDepth 16384 in
def ZzN : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZhT : ZH := (ZzN.map (ZK true ZkS),[],[[]],[3,5,7,8,9],[0,1,2,4,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxP : ZE true Zdv ZbY ZhT := Zx (Zs ZpE (by decide +kernel)) (by decide +kernel)
def ZxQ : List Nat := [8,32,128,256,512]
def ZxR : List Nat := [1,2,4,16,64,1024,2048,4096,8192,16384,32768]
def ZrV := Zd ZhT.cuts
def ZrW := Zd (ZhT.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrX : ZD true Zdv ZbY ZqP ZhT 1 1 2047 5 11 2048 17600780175361 36028797018963967 ZxQ ZxR ZrV ZrW := Zt ZhS ZxP (by decide +kernel)
set_option maxRecDepth 16384 in
def ZzO : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zgl : List (List Nat) := [[w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrY : Zp true ZbY 4 Zgl := Zf (nl := 0) (nx := []) (Zb ZzO 2 [1248]) ZrX (Zq true ZbY 3) rfl rfl (by decide +kernel)
def ZBd := Zd Zgl
set_option maxRecDepth 16384 in
lemma ZBe : 1 = Zgl.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZzP : ZN true Zdv ZbY 5 := Zr ZhS ZrY (by decide +kernel)

def ZbZ : Nat := 434041037028460038
def Zdw : List Nat := [0,1,2]
def ZqQ : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
lemma ZeG : Zu ZbZ Zdw ZqQ = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZrZ : Za true Zdw ZbZ (15,3,[0,1],false) := Ze (w := 0) ZeG ZW ZZ (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZkT : List ZA := [(15,3,[0,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpF : ∀ p ∈ ZkT, Za true Zdw ZbZ p := by
  intro p hp
  simp only [ZkT, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZrZ
set_option maxRecDepth 16384 in
def ZzQ : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZhU : ZH := (ZzQ.map (ZK true ZkT),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxS : ZE true Zdw ZbZ ZhU := Zx (Zs ZpF (by decide +kernel)) (by decide +kernel)
def ZxT : List Nat := [2,4]
def ZxU : List Nat := [1,8,16,32,64,128]
def Zsa := Zd ZhU.cuts
def Zsb := Zd (ZhU.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsc : ZD true Zdw ZbZ ZqQ ZhU 1 1 63 2 6 64 65 4095 ZxT ZxU Zsa Zsb := Zt ZeG ZxS (by decide +kernel)
set_option maxRecDepth 16384 in
def ZzR : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zgm : List (List Nat) := [[w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsd : Zp true ZbZ 3 Zgm := Zf (nl := 0) (nx := []) (Zb ZzR 2 [480]) Zsc (Zq true ZbZ 2) rfl rfl (by decide +kernel)
def ZBf := Zd Zgm
set_option maxRecDepth 16384 in
lemma ZBg : 1 = Zgm.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqR : ZN true Zdw ZbZ 4 := Zr ZeG Zsd (by decide +kernel)

def Zca : Nat := 2170205185142300190
def Zdx : List Nat := [0,1,2]
def ZqS : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
lemma Zdy : Zu Zca Zdx ZqS = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zse : Za true Zdx Zca (51,3,[0,2],false) := Ze (w := 0) Zdy ZW ZZ (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZkU : List ZA := [(51,3,[0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpG : ∀ p ∈ ZkU, Za true Zdx Zca p := by
  intro p hp
  simp only [ZkU, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zse
set_option maxRecDepth 16384 in
def ZzS : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZhV : ZH := (ZzS.map (ZK true ZkU),[],[[]],[1,2,3,4],[0,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxV : ZE true Zdx Zca ZhV := Zx (Zs ZpG (by decide +kernel)) (by decide +kernel)
def ZxW : List Nat := [2,4,8,16]
def ZxX : List Nat := [1,32,64,128]
def Zsf := Zd ZhV.cuts
def Zsg := Zd (ZhV.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsh : ZD true Zdx Zca ZqS ZhV 1 1 15 4 4 16 4369 65535 ZxW ZxX Zsf Zsg := Zt Zdy ZxV (by decide +kernel)
set_option maxRecDepth 16384 in
def ZzT : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zgn : List (List Nat) := [[w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsi : Zp true Zca 3 Zgn := Zf (nl := 0) (nx := []) (Zb ZzT 2 [736]) Zsh (Zq true Zca 2) rfl rfl (by decide +kernel)
def ZBh := Zd Zgn
set_option maxRecDepth 16384 in
lemma ZBi : 1 = Zgn.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZkV : ZN true Zdx Zca 4 := Zr Zdy Zsi (by decide +kernel)

def Zcb : Nat := 7668058320836127338
def Zdz : List Nat := [0,1,2]
def ZqT : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6)]
set_option maxHeartbeats 0 in
lemma ZdA : Zu Zcb Zdz ZqT = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zsj : Za true Zdz Zcb (240,3,[0,1],false) := Ze (w := 4) ZdA ZW ZZ (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZkW : List ZA := [(240,3,[0,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpH : ∀ p ∈ ZkW, Za true Zdz Zcb p := by
  intro p hp
  simp only [ZkW, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zsj
set_option maxRecDepth 16384 in
def ZzU : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def ZhW : ZH := (ZzU.map (ZK true ZkW),[],[[]],[1,3,5,6],[0,2,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxY : ZE true Zdz Zcb ZhW := Zx (Zs ZpH (by decide +kernel)) (by decide +kernel)
def ZxZ : List Nat := [2,8,32,64]
def Zya : List Nat := [1,4,16,128]
def Zsk := Zd ZhW.cuts
def Zsl := Zd (ZhW.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsm : ZD true Zdz Zcb ZqT ZhW 1 1 15 4 4 16 4369 65535 ZxZ Zya Zsk Zsl := Zt ZdA ZxY (by decide +kernel)
set_option maxRecDepth 16384 in
def ZzV : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zgo : List (List Nat) := [[w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsn : Zp true Zcb 3 Zgo := Zf (nl := 0) (nx := []) (Zb ZzV 2 [736]) Zsm (Zq true Zcb 2) rfl rfl (by decide +kernel)
def ZBj := Zd Zgo
set_option maxRecDepth 16384 in
lemma ZBk : 1 = Zgo.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZkX : ZN true Zdz Zcb 4 := Zr ZdA Zsn (by decide +kernel)

def Zbm : Nat := 502721979333871354
def Zcc : List Nat := [0,1,2,3]
def ZqU : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
lemma Zcd : Zu Zbm Zcc ZqU = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zso : Za true Zcc Zbm (65280,4,[0,1,2],false) := Ze (w := 8) Zcd ZeG ZqR (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsp : Za true Zcc Zbm (52428,4,[0,2,3],false) := Ze (w := 2) Zcd Zdy ZkV (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsq : Za true Zcc Zbm (3855,4,[0,1,3],false) := Ze (w := 0) Zcd ZdA ZkX (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZkY : List ZA := [(65280,4,[0,1,2],false),(52428,4,[0,2,3],false),(3855,4,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpI : ∀ p ∈ ZkY, Za true Zcc Zbm p := by
  intro p hp
  simp only [ZkY, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Zso
  · exact Zsp
  · exact Zsq
set_option maxRecDepth 16384 in
def ZzW : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
def ZhX : ZH := (ZzW.map (ZK true ZkY),[],[[]],[1,3,4,5,6,7,9,10],[0,2,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyb : ZE true Zcc Zbm ZhX := Zx (Zs ZpI (by decide +kernel)) (by decide +kernel)
def Zyc : List Nat := [2,8,16,32,64,128,512,1024]
def Zyd : List Nat := [1,4,256,2048,4096,8192,16384,32768]
def Zsr := Zd ZhX.cuts
def Zss := Zd (ZhX.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zst : ZD true Zcc Zbm ZqU ZhX 3 3 255 8 8 256 72340172838076673 18446744073709551615 Zyc Zyd Zsr Zss := Zt Zcd Zyb (by decide +kernel)
set_option maxRecDepth 16384 in
def ZzX : List (List Nat) := [[0,2,1]]
set_option maxRecDepth 16384 in
def Zgp : List (List Nat) := [[w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsu : Zp true Zbm 5 Zgp := Zf (nl := 0) (nx := []) (Zb ZzX 10 [0x7e03e11e03e11e2]) Zst (Zq true Zbm 4) rfl rfl (by decide +kernel)
def ZBl := Zd Zgp
set_option maxRecDepth 16384 in
lemma ZBm : 1 = Zgp.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZkZ : ZN true Zcc Zbm 6 := Zr Zcd Zsu (by decide +kernel)

def Zbn : Nat := 3238137542137097456
def Zce : List Nat := [0,1,2,3]
def ZqV : List (Nat × Nat × Nat) := [(0,12,13),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
lemma ZcJ : Zu Zbn Zce ZqV = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zsv : Za true Zce Zbn (65280,4,[0,1,2],false) := Ze (w := 8) ZcJ ZaM Zbj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsw : Za true Zce Zbn (43690,4,[2,1,3],false) := Ze (w := 1) ZcJ ZdA ZkX (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zsx : Za true Zce Zbn (17476,3,[2,3],false) := Ze (w := 2) ZcJ ZW ZZ (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zla : List ZA := [(65280,4,[0,1,2],false),(43690,4,[2,1,3],false),(17476,3,[2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpJ : ∀ p ∈ Zla, Za true Zce Zbn p := by
  intro p hp
  simp only [Zla, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Zsv
  · exact Zsw
  · exact Zsx
set_option maxRecDepth 16384 in
def ZzY : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
def ZhY : ZH := (ZzY.map (ZK true Zla),[],[[]],[4,5,6,7,10,11,13],[0,1,2,3,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zye : ZE true Zce Zbn ZhY := Zx (Zs ZpJ (by decide +kernel)) (by decide +kernel)
def Zyf : List Nat := [16,32,64,128,1024,2048,8192]
def Zyg : List Nat := [1,2,4,8,256,512,4096,16384,32768]
def Zsy := Zd ZhY.cuts
def Zsz := Zd (ZhY.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsA : ZD true Zce Zbn ZqV ZhY 3 3 511 7 9 512 18049651735527937 9223372036854775807 Zyf Zyg Zsy Zsz := Zt ZcJ Zye (by decide +kernel)
set_option maxRecDepth 16384 in
def ZzZ : List (List Nat) := [[2,0,1]]
set_option maxRecDepth 16384 in
def Zgq : List (List Nat) := [[w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsB : Zp true Zbn 5 Zgq := Zf (nl := 0) (nx := []) (Zb ZzZ 10 [0x6e12e02e1228e0]) ZsA (Zq true Zbn 4) rfl rfl (by decide +kernel)
def ZBn := Zd Zgq
set_option maxRecDepth 16384 in
lemma ZBo : 1 = Zgq.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqW : ZN true Zce Zbn 6 := Zr ZcJ ZsB (by decide +kernel)

def Zcf : Nat := 12320910682756000508
def ZdB : List Nat := [0,1,2,3]
def ZqX : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
lemma ZhZ : Zu Zcf ZdB ZqX = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZsC : Za true ZdB Zcf (3855,3,[0,1,3],false) := Ze (w := 0) ZhZ Zbx Zcs (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlb : List ZA := [(3855,3,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpK : ∀ p ∈ Zlb, Za true ZdB Zcf p := by
  intro p hp
  simp only [Zlb, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZsC
set_option maxRecDepth 16384 in
def ZAa : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zia : ZH := (ZAa.map (ZK true Zlb),[],[[]],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyh : ZE true ZdB Zcf Zia := Zx (Zs ZpK (by decide +kernel)) (by decide +kernel)
def Zyi : List Nat := [4,8,16,32,64,128,512,2048,8192,32768]
def Zyj : List Nat := [1,2,256,1024,4096,16384]
def ZsD := Zd Zia.cuts
def ZsE := Zd (Zia.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsF : ZD true ZdB Zcf ZqX Zia 1 1 63 10 6 64 18300341342965825 1152921504606846975 Zyi Zyj ZsD ZsE := Zt ZhZ Zyh (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAb : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zgr : List (List Nat) := [[w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsG : Zp true Zcf 3 Zgr := Zf (nl := 0) (nx := []) (Zb ZAb 1 [0]) ZsF (Zq true Zcf 2) rfl rfl (by decide +kernel)
def ZBp := Zd Zgr
set_option maxRecDepth 16384 in
lemma ZBq : 1 = Zgr.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAc : ZN true ZdB Zcf 4 := Zr ZhZ ZsG (by decide +kernel)

def ZL : Nat := 89134710445091724
def ZQ : List Nat := [0,1,2,3,4]
def ZqY : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,2,6),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
lemma ZU : Zu ZL ZQ ZqY = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZsH : Za true ZQ ZL (4294901760,7,[0,1,2,3],false) := Ze (w := 16) ZU ZkI ZAP (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZsI : Za true ZQ ZL (1431655765,7,[4,1,3,2],false) := Ze (w := 0) ZU Zjh ZwK (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZsJ : Za true ZQ ZL (252645135,6,[1,0,3,4],false) := Ze (w := 0) ZU Zdf Zxj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZsK : Za true ZQ ZL (858993459,7,[2,0,3,4],false) := Ze (w := 0) ZU ZbR ZxO (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZsL : Za true ZQ ZL (4042322160,5,[0,1,3,4],false) := Ze (w := 4) ZU ZhS ZzP (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZsM : Za true ZQ ZL (2863311530,6,[1,2,3,4],false) := Ze (w := 1) ZU Zcd ZkZ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZsN : Za true ZQ ZL (16711935,6,[0,4,1,2],false) := Ze (w := 0) ZU ZcJ ZqW (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZsO : Za true ZQ ZL (15728880,4,[0,4,1],false) := Ze (w := 4) ZU ZaM Zbj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZsP : Za true ZQ ZL (2694881440,4,[1,3,4],false) := Ze (w := 5) ZU Zdy ZkV (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZsQ : Za true ZQ ZL (10485920,3,[1,4],false) := Ze (w := 5) ZU ZW ZZ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZpL : Za true ZQ ZL (11141120,3,[1,2],false) := Ze (w := 17) ZU ZW ZZ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZpM : Za true ZQ ZL (1285,3,[1,3],false) := Ze (w := 0) ZU ZW ZZ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZpN : Za true ZQ ZL (808464432,4,[0,4,3],false) := Ze (w := 4) ZU ZaM Zbj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZpO : Za true ZQ ZL (286331153,4,[4,3,2],false) := Ze (w := 0) ZU ZaM Zbj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZpP : Za true ZQ ZL (1431633920,6,[1,2,3],false) := Ze (w := 16) ZU Zcr Zjf (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZpQ : Za true ZQ ZL (4278255360,4,[4,1,2,0],true) := Ze (w := 8) ZU ZhZ ZAc (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZpR : Za true ZQ ZL (572662306,4,[2,3,4],false) := Ze (w := 1) ZU ZaM Zbj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZpS : Za true ZQ ZL (538976288,3,[3,4],false) := Ze (w := 5) ZU ZW ZZ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZpT : Za true ZQ ZL (251662080,3,[4,1,0],true) := Ze (w := 8) ZU Zbx Zcs (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZpU : Za true ZQ ZL (5570645,4,[4,1,2],false) := Ze (w := 0) ZU ZaM Zbj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZpV : Za true ZQ ZL (84213760,3,[1,3],false) := Ze (w := 16) ZU ZW ZZ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZpW : Za true ZQ ZL (286326784,3,[2,3],false) := Ze (w := 16) ZU ZW ZZ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZpX : Za true ZQ ZL (5570560,3,[1,2],false) := Ze (w := 16) ZU ZW ZZ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZpY : Za true ZQ ZL (855651072,3,[4,2,0],true) := Ze (w := 8) ZU Zbx Zcs (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlc : List ZA := [(4294901760,7,[0,1,2,3],false),(1431655765,7,[4,1,3,2],false),(252645135,6,[1,0,3,4],false),(858993459,7,[2,0,3,4],false),(4042322160,5,[0,1,3,4],false),(2863311530,6,[1,2,3,4],false),(16711935,6,[0,4,1,2],false),(15728880,4,[0,4,1],false),(2694881440,4,[1,3,4],false),(10485920,3,[1,4],false),(11141120,3,[1,2],false),(1285,3,[1,3],false),(808464432,4,[0,4,3],false),(286331153,4,[4,3,2],false),(1431633920,6,[1,2,3],false),(4278255360,4,[4,1,2,0],true),(572662306,4,[2,3,4],false),(538976288,3,[3,4],false),(251662080,3,[4,1,0],true),(5570645,4,[4,1,2],false),(84213760,3,[1,3],false),(286326784,3,[2,3],false),(5570560,3,[1,2],false),(855651072,3,[4,2,0],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZpZ : ∀ p ∈ Zlc, Za true ZQ ZL p := by
  intro p hp
  simp only [Zlc, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ZsH
  · exact ZsI
  · exact ZsJ
  · exact ZsK
  · exact ZsL
  · exact ZsM
  · exact ZsN
  · exact ZsO
  · exact ZsP
  · exact ZsQ
  · exact ZpL
  · exact ZpM
  · exact ZpN
  · exact ZpO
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
set_option maxRecDepth 16384 in
def ZAd : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,1,2)]),(0,[(3,1,2)]),(0,[(1,1,3)]),(0,[(3,1,3)]),(0,[(0,2,3)]),(0,[(1,2,3)]),(0,[(2,2,3)]),(0,[(3,2,3)]),(1,[]),(2,[]),(3,[]),(1,[(1,2,3)]),(4,[]),(5,[]),(3,[(1,0,2)]),(1,[(1,2,3),(0,0,4)]),(3,[(1,0,2),(0,3,4)]),(2,[(0,2,3)]),(6,[]),(1,[(1,1,2)]),(5,[(1,0,2)]),(7,[]),(8,[(1,0,1)]),(9,[]),(10,[]),(11,[]),(0,[(1,0,1),(3,2,4)]),(12,[]),(13,[]),(14,[]),(15,[]),(1,[(0,0,3),(1,1,2)]),(16,[]),(1,[(1,1,3),(1,1,2)]),(17,[]),(18,[]),(19,[]),(1,[(1,1,3)]),(1,[(1,1,2),(1,2,3),(1,1,3)]),(0,[(1,1,2),(1,2,3),(1,1,3)]),(0,[(1,1,2),(1,1,3),(0,2,5)]),(0,[(1,1,2),(1,1,3)]),(0,[(2,2,3),(1,1,2)]),(3,[(2,0,2)]),(0,[(1,1,2),(3,3,4)]),(3,[(0,0,3)]),(0,[(1,2,3),(3,1,4)]),(3,[(3,2,3)]),(20,[]),(3,[(3,1,2)]),(3,[(0,1,2)]),(21,[]),(1,[(1,1,2),(1,2,3)]),(1,[(1,1,2),(1,3,4)]),(14,[(1,0,2)]),(3,[(3,1,2),(0,2,3)]),(0,[(1,2,3),(1,1,3)]),(3,[(0,0,2)]),(0,[(1,1,2),(1,3,4)]),(0,[(1,1,3),(3,2,4)]),(1,[(1,1,2),(0,0,3),(1,1,5)]),(1,[(1,1,2),(0,0,3),(1,2,5)]),(1,[(0,0,3),(1,1,2),(1,4,5)]),(3,[(0,2,3)]),(2,[(3,0,2)]),(22,[]),(23,[]),(2,[(3,1,2)]),(1,[(0,0,3),(1,1,4)]),(1,[(0,0,3),(1,1,4),(3,2,5)]),(1,[(0,0,3),(1,2,4)]),(1,[(0,0,3),(1,2,4),(3,1,5)])]
set_option maxRecDepth 16384 in
def Zib : ZH := (ZAd.map (ZK true Zlc),[],[[]],[2,3,7,8,9,11,13,15,18,19,20,21,24],[0,1,4,5,6,10,12,14,16,17,22,23,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyk : ZE true ZQ ZL Zib := Zx (Zs ZpZ (by decide +kernel)) (by decide +kernel)
def Zyl : List Nat := [4,8,128,256,512,2048,8192,32768,262144,524288,1048576,2097152,16777216]
def Zym : List Nat := [1,2,16,32,64,1024,4096,16384,65536,131072,4194304,8388608,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def ZsR := Zd Zib.cuts
def ZsS := Zd (Zib.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZbK : ZD true ZQ ZL ZqY Zib 72 72 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) Zyl Zym ZsR ZsS := Zt ZU Zyk (by decide +kernel)
set_option maxRecDepth 16384 in
def ZdC : List (List Nat) := [[23,34,24,25,27,35,29,9,21,13,54,18,48,10,5,51],[19,14,8,36,47,43,45,28,0,66,11,63,49,22,32,30],[20,64,2,57,58,15,72,16,50,12,65,46,17,73,75,74],[59,76,33,79,78,77,81,44,80,83,82,52,31,56,41,37],[86,87,88,89,84,85,1,3,91,94,98,99,90,92,93,96],[95,97,100,101,38,53,116,112,108,117,114,110,103,106,105,102],[109,111,113,115,104,107,6,7,4,62,39,61,60,69,71,138],[42,129,130,128,121,131,141,134,142,127,125,124,122,140,68,132],[133,118,119,120,126,136,135,137,139,123,55,40,26,67,70,144],[161,145,146,147,148,160,162,143,159,151,158,152,153,149,150,156],[155,157,154]]
set_option maxRecDepth 16384 in
def Zgs : List (List Nat) := [[0x3fc33cc03fc33cc,w2,w0,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsT : Zp true ZL 4 Zgs := Zf (nl := 0) (nx := []) (Zb ZdC 0 []) ZbK (Zq true ZL 3) rfl rfl (by decide +kernel)
def ZsU := Zd Zgs
set_option maxRecDepth 16384 in
lemma ZsV : 1 = Zgs.length := rfl
set_option maxRecDepth 16384 in
def Zgt : List (List Nat) := [[w27,w55,w7,w39,w1],[w2,w55,w14,w7,w39,w1],[w150,w192,w2,w0,w5,w1],[w88,w2,w0,w3,w151,w1],[0xf3c0f3c0f3c0f3c,w2,w0,w3,w1],[w193,w51,w0,w5,w3,w1],[w51,w0,w5,w3,w151,w1],[0x5574557455745574,w0,w5,w3,w1],[w2,w0,w5,w152,w153,w1],[w2,w5,w152,w89,w7,w1],[0xcffcc000cffcc,w2,w0,w5,w3,w57],[w0,w5,0xf5f45544f5f45544,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsW : Zp true ZL 5 Zgt := Zf (nl := 1) (nx := ZsU) (Zb ZdC 22 [0x1e2c0e51e2c0e91f,0x24bcbc32c2c331e5,188430]) ZbK ZsT ZsV rfl (by decide +kernel)
def ZsX := Zd Zgt
set_option maxRecDepth 16384 in
lemma ZsY : 12 = Zgt.length := rfl
set_option maxRecDepth 16384 in
def Zgu : List (List Nat) := [[w2,w0,w5,w3,w57],[w194,w2,w5,w3,w7,w1],[w2,w0,w5,w3,0xffdcffdcffdcffdc,w1],[w2,w0,w5,w3,w153,w1],[w2,w55,w7,w39,w1],[w195,w90,w0,w5,w3],[w154,w88,w2,w0,w3,w1],[w154,w51,w0,w5,w3,w1],[w155,w51,w0,w5,w3,w1],[w101,w27,w0,w5,w7,w1],[w101,w2,w0,w5,w14,w7,w1],[w88,w27,w0,w5,w3,w1],[w88,w2,w0,w102,w3,w1],[w88,w2,w0,w5,w3,w14,w1],[w156,w2,w0,w15,w3,w7,w1],[w121,w2,w0,w5,w134,w1],[w122,w90,w0,w5,w3,w1],[w120,w2,w0,w3,w57],[w51,w0,w15,w5,w3,w1],[w51,w0,w102,w5,w3,w1],[w51,w0,w5,w3,w14,w7,w1],[w51,w0,w5,w3,w14,w1],[w90,w0,w5,w3,w7,w1],[w90,w0,w5,w3,w57],[w90,w0,w5,w3,w57,w1],[w27,w0,w5,w3,w123,w1],[w27,w0,w5,w7,w39,w1],[w27,w5,w55,w3,w7,w1],[w196,w0,w5,w3,w57],[w2,w0,w15,w3,w123,w1],[w2,w0,w15,w7,w39,w1],[w2,w0,w5,w197,w3,w7],[w2,w0,w5,w3,w14,w123,w1],[w2,w0,w5,w3,w7,w57],[w2,w0,w5,w3,w7,w57,w1],[w2,w0,w5,w3,w57,w134],[w2,w0,w5,w198,w7,w1],[w2,w0,w5,w14,w7,w39,w1],[w2,w0,w5,w7,w134,w1],[w2,w0,w71,w3,w57],[w2,w199,w5,w3,w7,w1],[w2,w15,w55,w3,w7,w1],[w2,w5,w89,w3,w7,w1],[w2,w5,w55,w3,w14,w7,w1],[w157,w0,w5,w3,w7,w1],[w0,w5,w200,w3,w7,w1],[w150,w2,w0,w5,w89,w3,w1],[w150,w2,w0,w5,w3,w1],[w192,w2,w0,w5,w89,w3,w1],[0xf0cffcc0f0cffcc,w2,w0,w5,w3,w1],[w193,w2,w0,w5,w3,w7,w1],[0x3330330033303300,w2,w0,w5,w3,w1],[w51,w201,w0,w5,w3,w7],[w51,w0,w5,w3,w7,0xffff5544ffff5544],[0x5554555455545554,w0,w5,w3,w7,w1],[w2,w201,w0,w5,w3,w7],[w2,0xaf8caf8caf8caf8c,w0,w5,w3,w1],[w2,w0,0xf0c0ffccf0c0ffcc,w5,w3,w7,w1],[w2,w0,w5,0xf3f03300f3f03300,w3,w1],[w2,w0,w5,0xfac8fac8fac8fac8,w3,w7,w1],[w2,w0,w5,w152,w89,w3,w1],[w2,w0,w5,w89,w3,w153,w1],[w2,w0,w5,w3,w7,w151,w1],[w2,w0,w5,w3,w7,w158],[w2,w0,w5,w3,w7,w158,w1],[w2,w0,w5,w3,w57,w202],[w2,w0,w5,w3,w158],[w2,w0,w5,w3,w202,w1],[w2,w0,w5,w3,0xfffcff00fffcff00,w1],[0xaabaaabaaabaaaba,w0,w5,w3,w7,w1],[0xaabbaaaaaabbaaaa,w0,w5,w3,w7,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsZ : Zp true ZL 6 Zgu := Zf (nl := 12) (nx := ZsX) (Zb ZdC 711 [0x3b7e1d9ecc00feac,0xc0e27e55e6b2e21d,0xc4c3531e23c9e034,0xc0e50de2fe2f2524,0x2c1e9cecec2e50e9,0xb00fe80bde2cbc4e,0xe85f2ff2f2d882e6,0xe56d559e00afe23,0x22e5008d053d50e4,0xe24e5220ea3e09d2,0x2e32e00e8b54e10,0xe03221e03e13325,0x15001e51e0550e15,0x31e500e5224e01e,0x881e43e2ebeb1e50,0x2fe22e10e22e33e2,0x51e13e500fe05e31,0x9e1ed52202e5ad22,0x8e250ea0e01e24e5,0x4c4c3e2550505f4f,0xe247e02e4cbcb7e2,0xe004fe1ae011fe13,0xe01e18d00ea1f02f,0x2e12e00f06600330,0xcbcb4e52e100e1bc,0xbc2e00e7d4c4c0e3,0x1331e58b8b2e03e5,0xe06d551e45e014fe,0x1e00b541e53e0330,0xe21e02e10f2e27e5,0x231b2342e26e841,0x54e4353e08e1354e,0xb5305032233fd530,0x6e03eeb5e0322334,0xe04e14c4c1e22e1b,0xf4c4c1e232d32248,0x2b2b8e541e803f03,0xfe34c4c0e20f4c4c,0xe12e7d1e200fe403,0x500e52242e015e03,0x52205f555e82b2b5,0x5bd5333e513f13f5,0x2d30e30f2e52230e,0xe217e08e10e4b1e2,0x51e26e1357e04e11,0xeebcbcb9934d5505,0xeb23f23f0ecd3e51,0x3322553354d055eb,0x1b1b2201e5d6e522,0x4e6c0eeb9931b3ad,0x4c33f33f0e0dcccc,0x7e02e13e2aa2e24c,0x2e22e122aa3e02e1,0xe45b5bbe210e23e0,0xe15e22ea6e247e02,0x5e204fe035217e02,0xde26c6c555e2001b,0xd534bd43440e235b,0x4b405dd46c6c130d,0xe00e51b1b23d39d3,0x534e4353e07e1350,0x9c339c9c2030339c,0xeeb2524e38e139c,0x2e9c7e31e012fe1,0xc4c23e04e459c9c0,0x23e80e4c4e30d0d4,0x4e217e09e15b5b0e,0x1e217e04e14ea]) ZbK ZsW ZsY rfl (by decide +kernel)
def Zta := Zd Zgu
set_option maxRecDepth 16384 in
lemma Ztb : 71 = Zgu.length := rfl
set_option maxRecDepth 16384 in
def Zgv : List (List Nat) := [[0xf0000000f0000,w2,w0,w5,w3,w1],[w155,w2,w0,w5,w3,w1],[0x303000003030000,w2,w0,w5,w3,w1],[w2,w0,w5,w3,w123,w1],[w135,w2,w0,w5,w3,w7,w1],[w135,w2,w0,w71,w3,w1],[w135,w2,w0,w55,w3,w1],[w63,w2,w0,w5,w55,w3,w1],[w63,w2,w0,w5,w3,w7,w1],[w63,w2,w0,w5,w3,w39,w1],[w101,w122,w2,w0,w5,w3,w1],[w101,w2,w0,w5,w7,w1],[w156,w2,w0,w5,w3,w7,w1],[w100,w2,w0,w3,w39,w1],[w121,w2,w0,w102,w5,w3,w1],[w121,w2,w0,w5,w39,w1],[w122,w2,w0,w5,w3,w39,w1],[w120,w2,w0,w5,w3,w7,w1],[w120,w2,w0,w3,w39,w1],[w2,w0,w102,w5,w22,w3],[w2,w0,w102,w5,w3,w7,w1],[w2,w0,w5,w71,w3,w7,w1],[w2,w0,w5,w3,w61,w7,w1],[w2,w0,w5,w3,w7,w39,w1],[w2,w0,w5,w3,w39,w1],[w2,w0,w5,w7,w39,w1],[w2,w0,w71,w3,w39,w1],[w2,w0,w55,w3,w39,w1],[w2,w21,w5,w3,w7,w1],[w2,w5,w55,w3,w7,w1],[w195,w2,w0,w5,w3,w39],[w154,w2,w0,w5,w3,w7,w1],[w155,w2,w0,w5,w3,w7,w1],[0xee00ee00ee00ee,w2,w0,w5,w3,w1],[0xfa00fa00fa00fa,w2,w0,w5,w3,w1],[0xfc00fc00fc00fc,w2,w0,w5,w3,w1],[w63,w157,w0,w5,w3,w1],[w189,w2,w0,w5,w3,w1],[0xf0a0f0a0f0a0f0a,w2,w0,w5,w3,w1],[w88,w2,w0,w5,w3,w7,w1],[w88,w2,w0,w5,w3,w1],[0xfff00000fff0000,w2,w0,w5,w3,w1],[w190,w2,w0,w5,w3,w1],[0x3322332233223322,w2,w0,w5,w3,w1],[w194,w2,w0,w5,w3,w1],[w51,w2,w0,w5,w3,w7,w1],[w51,w0,w5,w3,w7,w1],[w51,w0,w5,w3,w1],[w90,w0,w5,w3,w39,w1],[w90,w0,w5,w3,w1],[w27,w0,w5,w3,w7,w1],[w196,w0,w5,w3,w39,w1],[w2,0xaaff0000aaff0000,w0,w5,w3],[w2,w0,0xccfcccfcccfcccfc,w5,w3,w1],[w2,w0,w159,w5,w3,w1],[w2,w0,0xccffccccccffcccc,w5,w3,w1],[w2,w0,0xcfcccfcccfcccfcc,w5,w3,w1],[w2,w0,0xcfcf0000cfcf0000,w5,w3,w1],[w2,w0,0xcfcfcccccfcfcccc,w5,w3,w1],[w2,w0,w199,w5,w3,w1],[w2,w0,0xddccddccddccddcc,w5,w3,w1],[w2,w0,w15,w5,w3,w7,w1],[w2,w0,w5,0xf0ff0000f0ff0000,w3,w1],[w2,w0,w5,0xf0fff0f0f0fff0f0,w3,w1],[w2,w0,w5,0xf3f0f3f0f3f0f3f0,w3,w1],[w2,w0,w5,0xf3f3f0f0f3f3f0f0,w3,w1],[w2,w0,w5,0xf5f0f5f0f5f0f5f0,w3,w1],[w2,w0,w5,w197,w3],[w2,w0,w5,w11,w3,w1],[w2,w0,w5,w203,w55,w3,w1],[w2,w0,w5,w203,w3,w1],[w2,w0,w5,w89,w3,w1],[w2,w0,w5,w3,0xff0f0000ff0f0000,w1],[w2,w0,w5,w3,0xff0fff00ff0fff00,w1],[w2,w0,w5,w3,0xff30ff30ff30ff30,w1],[w2,w0,w5,w3,w204,w1],[w2,w0,w5,w3,w198,w1],[w2,w0,w5,w3,w14,w7,w1],[w2,w0,w5,w3,w14,w1],[w2,w0,w5,w3,w13,w1],[w2,w0,w5,w3,w7,0xffeeffeeffeeffee,w1],[w2,w0,w5,w3,w7,w123,w1],[w2,w0,w5,w3,w57],[w2,w0,w5,w3,w57,w39],[w2,w0,w5,w3,w57,w39,w1],[w2,w0,w5,w3,w57,w1],[w2,w0,w5,w3,0xfff0f0f0fff0f0f0,w1],[w2,w0,w5,w3,w134,w1],[w2,w5,w11,w3,w1],[w157,w0,w5,w3,w1],[w0,w5,w200,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztc : Zp true ZL 7 Zgv := Zf (nl := 71) (nx := Zta) (Zb ZdC 1947 [0xc30e0ae462e092e0,0x3ea92e31e214fe1b,0xe9b07fe34b7e30e2,0x403fe34e0ee19e35,0xfe194e07b01fe0de,0x44661e443f35e00d,0xe41e01eab00551e0,0x6e0353e02253eab4,0x22343e0355e01eab,0x706fe2309fe2ee03,0x53f43e8770cfe08e,0xb40f332e0be8353f,0xdbdb2022e85e31e9,0xdb3e35e81e5887e3,0xb22551eab1f0e2db,0x4e23ea1e4b5e51e9,0x50e21e9b001e22ea,0xfb222e02e233528e,0x3b2e1b3e20e03eeb,0x38e55eeb1e29e33e,0x43e31e24b4b5e22e,0xe24e10e22e38e24e,0xde1bdce18cee4332,0x54e08e1522fdbe42,0x17ea551b63f1e01b,0xe4b5e0350f3e04e,0xe319fe12e78e11ea,0xe852e02e4331b1b0,0x8e23e6c1e873f6c1,0xe6cbbbb22ebb4efc,0xe0886c6c7e860f21,0x2e306fe415fe0443,0xb432e41e325522e4,0x30e3b8e170f47e34,0x2e3c1e3b3e30e20e,0x2d1f2e02b0e3cc1f,0xf51e24d4c1e20b0e,0x4e12e5b1e06e283,0xbe11e20e14e512e,0x5e002fe12efb03fe,0x32e014fe32e280f2,0x51ea02fe04e3bc3e,0xbbbbaad0f59eae1f,0xe20ebb001ebbf1f5,0x553550b0e502f553,0x3551e493f553553d,0xc333e50e7c90f1e5,0x2e41e22e5b6e02e7,0xe23e844e81e41e5c,0xf2e234c1e5c3a3f4,0xe8b1e20e47c0e212,0xe8b1e3c1e8b4e1b,0x6e08e25e5b0e2be5,0xe0e0f1e05b4e0fb5,0xb2d43e6b1e03e41,0x5050e06e4752e40e,0x2f552233554e6b0e,0x6fefb07c7c0032f2,0xe706fe6b1e3b9ec0,0xc3bec2e3b776eec3,0xfe1f0fae15e3bb,0xae442fbe403e6b6d,0x520f20f52f443e6b,0xe8ee44e205fe03e4,0x12e262f2ee81efb6,0xb6e000fe46d00cfe,0x2e5bae5c01fe01e6,0x2e5b4e5c0b2e08e2,0x1fce05e22b04fe0,0x1fe872f3e86dce0,0xf82f1e848e80b0b,0xe0bc000fe3b530f3,0x58e004fe4ad4e06e,0xe50e05b5b55b3f25,0x535300c3f2251e41,0xe50e00eab008d505,0x531b1b3449d0e531,0x4b3e50e21ead3f25,0xe9b55aadd56ea51e,0xfecb1ea336e50e20,0xe0becb07fe26e001,0xbfe3ae833228e39,0x3e8aeab6e09e37e2,0xe85eab06fe01ecd3,0x6e32233220e31e6b,0x8e005fe21e304fe2,0xfee90e30e25e88e4,0xe89e41e80e43e015,0x10e30e25e004fe11,0xe83e420e4ee00ffe,0xe057c7c03558c8c0,0xe842e81e46e0ed50,0x55d5da0f0e459d54,0xe1300e5d5e004fe1,0x28e35e090f0e010f,0x21e30afe27e1b332,0x3448e38e9226e3ae,0xe17e39e40ffe3443,0xb08fe10e27e8b02f,0x6b02fe11e29e11e8,0xe11e0d30e46c6c0e,0x2eb0d0d0ce42d08f,0x24ea6e08b8b0e12e,0xb6e01e1c20e1e3f2,0x17e02e13ea0e20e5,0x5b0e23e121e1c1e2,0xe01104f22f3f221e,0x1001e1c1e24e1c0,0x225008d50011f510,0x51e231f21f1e21e1,0xf1e09e1c00fe9dd,0xcfe16ee00e20022d,0x21e051f41f03fe00,0x424e0f2e4de900ad,0x2882225f1e870f22,0xdc2e4b1c1cde5b0e,0x51edc1e8b6edc01f,0x3561f535bd55f0f5,0xee09ea0ecb1eaed5,0x71f303fe00cfe19,0x2321be61e900661e,0xfe04e0b2e10e22e3,0x38e07eab3e05e707,0x7b0e296e2de01e1b,0xe28e301fe9b01fe3,0xe238e22e9b0e31ff,0xce4016fe10cfe200,0x3e0b340e20e42e0b,0x31b1b27fe11e21e4,0x7e1b18fe100fe1b3,0xe103fe1b441b1b44,0x6e10e35e3cc1f13f,0xe30e20e3c20e3c4d,0x900fe11e23e70e10,0xe0bce12be15b5bae,0x1e25e1310e20e12,0x11f505535325b250,0xc72f02e8c0b58c8c,0x3e42b2b2e50e02e8,0x1f1e542f5514f225,0x1b1b34450f553558,0xe201fe360e29ae23,0xfe1be202fe36e231,0x41e018fe10afe221,0xe13e01e2300fe05e,0x4fe18e33e05e324f,0xfe008fe4fbfb6e90,0x43e69e93e01e2300,0xe82e32412f23222e,0x333e03320e8c0e21,0x8c5e0b8e77e23322,0x32e0b6e71e30e20e,0xe20e31e2335e0b1e,0x6e400ee140f32e00,0xe302e3ae0dbdb1e3,0xfebb01fe37b0e39a,0xdb3e80e324fee301,0x313113311335e11e,0xbb6e71edb34f34f1,0x7e74edb5ebbf1fbb,0xf74f64f3d54f044f,0x1e1b13fe09edb084,0x1b13fe03ae008fe3,0x6e1b4e005fe1b01e,0xe40e3050e331fe1,0xe4b32e51efe4b442,0xe908fe29e4b6e302,0x3c3c4d3e2d1f3e02,0x1f9ea6e204fe07e2,0x2e0c21e0c82f31f2,0xf30505fd52f0c0c2,0xe4b0e7c55a0f392,0xe7c0e4c0e7c4c4c,0x3fe300fe0c0cfe35,0xfea1e30ea1e30ea0,0x1e03e0c0e00c0c08,0xea003300331e03ea,0xc1e24e5b5ea3e0b7,0x21ecbbe53e8b2e11,0xe05b4e061f50e05e,0xe52d440e02e494f1,0xf30abab005e481f1,0xb4fa4f559c9c92,0x80f0062f3e107c7c,0xf40432f1e42e31e0,0x30a2f2e30e0334c4,0xe451f4e071f03fe0,0x9e30e3b02fe008f,0xe205fe003fe141f,0x210fe30e03b3b3e0,0x2e344d4f0e32422f,0x2e30e3b06fe31e3b,0xb7e01ffe11e31e3b,0xe0305e3bc6e39e3,0xf0e233003efc0e72,0x2febeb1e71e3b35,0xb453d54eb60febeb,0xb8803fe71e3be4fe,0x2e34e3bbc3a2f4e3,0xb1e32e0b4e76e232,0xfe90e2332231e0,0xe61e01e601b1f2e1,0x95e75e601e1f6e15,123518]) ZbK ZsZ Ztb rfl (by decide +kernel)
def Ztd := Zd Zgv
set_option maxRecDepth 16384 in
lemma Zte : 91 = Zgv.length := rfl
set_option maxRecDepth 16384 in
def Zgw : List (List Nat) := [[w135,w2,w0,w5,w3,w1],[w63,w2,w0,w5,w3,w1],[w101,w2,w0,w5,w3,w1],[w156,w2,w0,w5,w3,w1],[w100,w2,w0,w5,w3,w1],[w121,w2,w0,w5,w3,w1],[w122,w2,w0,w5,w3,w1],[w120,w2,w0,w5,w3,w1],[0x5500550055005500,w2,w0,w5,w3,w1],[w2,w0,w21,w5,w3,w1],[w2,w0,w6,w5,w3,w1],[w2,w0,w102,w5,w3,w1],[w2,w0,w5,w71,w3,w1],[w2,w0,w5,w55,w3,w1],[w2,w0,w5,w22,w3,w1],[w2,w0,w5,w3,w61,w1],[w2,w0,w5,w3,w7,w1],[w2,w0,w5,w3,w39,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztf : Zp true ZL 8 Zgw := Zf (nl := 91) (nx := Ztd) (Zb ZdC 777 [0xe7f3f0e760e790e7,0xeb2f0e741f2e72b0,0xe7ad0e030345f00,0xb6d00e79d02e31e0,0xe30b2e7331b1b30a,0x55f9d1f0e631b1b2,0x9b2d3e3f29b9b3e6,0x1e672bc3b4f2739b,0x239b8d300fe60b0b,0x2e323bd31e629bdd,0xb60e0b90e0b2e60b,0xb0b2b0e0b83f0e0,0xc3f20ec2f3e0b41f,0xe0bed0b2e45e25e1,0x2270b72e0bfd2240,0x73f42b05e60e200,0x65f00b00e62b44d,0x2e400fe60e70b0bc,0x6e6771e01e60490f,0x71e2b777b0e790e7,0xb0f0e70b0e775f0e,0x2e313135e163f40e,0x34e7a0f777e2b1e7,0xe0b90e0b3b0fb0f,0xba4f0e0b2b0b0b7b,0x4f20ec0f3e0b70e0,0xb4e2b1e25e01e2b9,0xb60f0b0b3e2b0b0,0xe0b88c0fc0f50f0e,0x3734d3c4f3738e60,0x2b0b4b2d385f4b0b,0x70f31e68e2bbe64e,0xb0e9a3f3e95e6fd3,0x9ce60b0e995f3e72,0xc80f2e12e93e7b0e,0x2e65e711f771e623,0x3f0e92b0e944f3e9,0xe7b04f699e670e94,0x2e14e64e91e7b992,0xe7b5e61e01e60e0b,0xb71f3e2b2e7bde93,0xb0e952f0e9794e2,0x61e04e60e932f0e9,0x23e762977223235e,0x78c8ca5f724f776e,0xe7332231e0b3e72b,0x7772f20ed2f1e0b1,0x5f75e60e22e32e0b,0xbbbbc5f0e704fe6b,0x4e650fbb21fbb3e7,0xe76770b0e7d5f0e7,0x7e7b1e6d0f371e63,0xf2e92b2e47b7b9e9,0xf0f884e62431f2f1,0x22f0e90b93e62ad7,0x47b6e19e6d4f61e9,0xb40f1e09140f40f9,0x2b2b1e72e2b11dbd,0x49d001f887e2b81f,0xa2f03d40b88dbdb7,0x4d41edbd3fb3f0b4,0x300306fe68ddbdb0,0x3e0b0c0ce5f0b0b3,0x3e0b70f5f0e0b1e6,0x7b0b4e60b5e6d0f3,0x8b8b1e0f2e15e9be,0x972e01e682f2e92b,0x1f2b2b01fe602f2e,0xb80f5b31f5b0e2b7,0xb14f5b5b0b5be0f0,0x64f9e1f5b5b906f7,0xe2b81f2b2b1ea74f,0x1f51f0b1e2b1e0b6,0x3d16f754fed0b6d6,0xfaa21fc1f62f712f,0xf26fddaa0b0e2b90,0xf0f3e12d92f1ea36,0xb906e4f62e011f00,0xb3bfb93f84f90fbf,0x51f0a0f4401f0e13,0xb3d06b6b60f0461f,0x770f3b3b4b1f46b6,0x3b3b72e0b770b7,0xf56f46fbd3b3b077,0xc06642f0e3b76f66,11]) ZbK Ztc Zte rfl (by decide +kernel)
def Ztg := Zd Zgw
set_option maxRecDepth 16384 in
lemma Zth : 18 = Zgw.length := rfl
set_option maxRecDepth 16384 in
def Zgx : List (List Nat) := [[w2,w0,w5,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zti : Zp true ZL 9 Zgx := Zf (nl := 18) (nx := Ztg) (Zb ZdC 38 [0xd7b90f7b2b7bbd7b,0xf2b1e6dd7b60f7b8,0xbad2b70f2b6d2ba0,0xed4dbc80ffd9d662,0x2d6650f3d66]) ZbK Ztf Zth rfl (by decide +kernel)
def ZBr := Zd Zgx
set_option maxRecDepth 16384 in
lemma ZBs : 1 = Zgx.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqZ : ZN true ZQ ZL 10 := Zr ZU Zti (by decide +kernel)

def stop_T : Nat := 230562969837682636
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,14,15),(1,0,2),(2,10,14),(3,0,8),(4,2,18),(5,13,45)]
set_option maxHeartbeats 0 in
lemma stop_B : Zu stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma stop_s_0 : Za true stop_R stop_T (17361641481138401520,10,[0,1,4,3,5],false) := Ze (w := 4) stop_B ZU ZqZ (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_Z : List ZA := [(17361641481138401520,10,[0,1,4,3,5],false)]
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
def stop_t : ZH := (stop_C.map (ZK true stop_Z),[],[[]],[2,3,6,7,8,9,10,11,12,13,15,19,23,24,25,27,29,31,34,35,38,39,40,41,42,43,44,48,49,52,53,56,57],[0,1,4,5,14,16,17,18,20,21,22,26,28,30,32,33,36,37,45,46,47,50,51,54,55,58,59,60,61,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_tp : ZE true stop_R stop_T stop_t := Zx (Zs stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,8,64,128,256,512,1024,2048,4096,8192,32768,524288,8388608,16777216,33554432,134217728,536870912,2147483648,17179869184,34359738368,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,281474976710656,562949953421312,4503599627370496,9007199254740992,72057594037927936,144115188075855872]
def stop_QM : List Nat := [1,2,16,32,16384,65536,131072,262144,1048576,2097152,4194304,67108864,268435456,1073741824,4294967296,8589934592,68719476736,137438953472,35184372088832,70368744177664,140737488355328,1125899906842624,2251799813685248,18014398509481984,36028797018963968,288230376151711744,576460752303423488,1152921504606846976,2305843009213693952,4611686018427387904,9223372036854775808]
def stop_C16 := Zd stop_t.cuts
def stop_K16 := Zd (stop_t.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_cfg : ZD true stop_R stop_T stop_E stop_t 1 1 2147483647 33 31 2147483648 (ofL [2147483649,8589934596,34359738384,137438953536,549755814144,2199023256576,8796093026304,35184372105216,140737488420864,562949953683456,2251799814733824,9007199258935296,36028797035741184,144115188142964736,576460752571858944,1073741824,4294967298]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,7]) stop_PM stop_QM stop_C16 stop_K16 := Zt stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def stop_d_10 : List (List Nat) := [[w2,w0,w5,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_l_10 : Zp true stop_T 10 stop_d_10 := Zf (nl := 0) (nx := []) (Zb stop_P 2 [184288]) stop_cfg (Zq true stop_T 9) rfl rfl (by decide +kernel)
def stop_x_10 := Zd stop_d_10
set_option maxRecDepth 16384 in
lemma stop_n_10 : 1 = stop_d_10.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_L : ZN true stop_R stop_T 11 := Zr stop_B stop_l_10 (by decide +kernel)

def Zcg : Nat := 538751326117037946
def ZdD : List Nat := [0,1,2,3]
def Zra : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
lemma Zic : Zu Zcg ZdD Zra = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Ztj : Za true ZdD Zcg (52428,6,[0,2,3],false) := Ze (w := 2) Zic Zcr Zjf (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zld : List ZA := [(52428,6,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqa : ∀ p ∈ Zld, Za true ZdD Zcg p := by
  intro p hp
  simp only [Zld, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Ztj
set_option maxRecDepth 16384 in
def ZAe : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zid : ZH := (ZAe.map (ZK true Zld),[],[[]],[1,3,4,5,6,8,9,10],[0,2,7,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyn : ZE true ZdD Zcg Zid := Zx (Zs Zqa (by decide +kernel)) (by decide +kernel)
def Zyo : List Nat := [2,8,16,32,64,256,512,1024]
def Zyp : List Nat := [1,4,128,2048,4096,8192,16384,32768]
def Ztk := Zd Zid.cuts
def Ztl := Zd (Zid.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztm : ZD true ZdD Zcg Zra Zid 1 1 255 8 8 256 72340172838076673 18446744073709551615 Zyo Zyp Ztk Ztl := Zt Zic Zyn (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAf : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zgy : List (List Nat) := [[w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztn : Zp true Zcg 6 Zgy := Zf (nl := 0) (nx := []) (Zb ZAf 2 [36832]) Ztm (Zq true Zcg 5) rfl rfl (by decide +kernel)
def ZBt := Zd Zgy
set_option maxRecDepth 16384 in
lemma ZBu : 1 = Zgy.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAg : ZN true ZdD Zcg 7 := Zr Zic Ztn (by decide +kernel)

def Zch : Nat := 7957419012188434030
def ZdE : List Nat := [0,1,2]
def Zrb : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
lemma ZdF : Zu Zch ZdE Zrb = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zto : Za true ZdE Zch (240,3,[0,1],false) := Ze (w := 4) ZdF ZW ZZ (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zle : List ZA := [(240,3,[0,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqb : ∀ p ∈ Zle, Za true ZdE Zch p := by
  intro p hp
  simp only [Zle, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zto
set_option maxRecDepth 16384 in
def ZAh : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zie : ZH := (ZAh.map (ZK true Zle),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyq : ZE true ZdE Zch Zie := Zx (Zs Zqb (by decide +kernel)) (by decide +kernel)
def Zyr : List Nat := [2,4,8,32,64]
def Zys : List Nat := [1,16,128]
def Ztp := Zd Zie.cuts
def Ztq := Zd (Zie.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztr : ZD true ZdE Zch Zrb Zie 1 1 7 5 3 8 4681 32767 Zyr Zys Ztp Ztq := Zt ZdF Zyq (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAi : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zgz : List (List Nat) := [[w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zts : Zp true Zch 3 Zgz := Zf (nl := 0) (nx := []) (Zb ZAi 2 [480]) Ztr (Zq true Zch 2) rfl rfl (by decide +kernel)
def ZBv := Zd Zgz
set_option maxRecDepth 16384 in
lemma ZBw : 1 = Zgz.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zlf : ZN true ZdE Zch 4 := Zr ZdF Zts (by decide +kernel)

def ZcK : Nat := 16782920098433788136
def ZeH : List Nat := [0,1,2]
def Zrc : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,1,5)]
set_option maxHeartbeats 0 in
lemma ZcL : Zu ZcK ZeH Zrc = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zrd : List ZA := []
lemma Zqc : ∀ p ∈ Zrd, Za true ZeH ZcK p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZAj : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zif : ZH := (ZAj.map (ZK true Zrd),[],[[]],[3,5,6,7],[0,1,2,4])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyt : ZE true ZeH ZcK Zif := Zx (Zs Zqc (by decide +kernel)) (by decide +kernel)
def Zyu : List Nat := [8,32,64,128]
def Zyv : List Nat := [1,2,4,16]
def Ztt := Zd Zif.cuts
def Ztu := Zd (Zif.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztv : ZD true ZeH ZcK Zrc Zif 0 0 15 4 4 16 4369 65535 Zyu Zyv Ztt Ztu := Zt ZcL Zyt (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAk : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgA : List (List Nat) := [[w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztw : Zp true ZcK 3 ZgA := Zf (nl := 0) (nx := []) (Zb ZAk 0 []) Ztv (Zq true ZcK 2) rfl rfl (by decide +kernel)
def ZBx := Zd ZgA
set_option maxRecDepth 16384 in
lemma ZBy : 1 = ZgA.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZeI : ZN true ZeH ZcK 4 := Zr ZcL Ztw (by decide +kernel)

def ZcM : Nat := 3327647950551526958
def ZeJ : List Nat := [0,1,2]
def Zre : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
lemma ZdG : Zu ZcM ZeJ Zre = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zrf : List ZA := []
lemma Zqd : ∀ p ∈ Zrf, Za true ZeJ ZcM p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZAl : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zig : ZH := (ZAl.map (ZK true Zrf),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyw : ZE true ZeJ ZcM Zig := Zx (Zs Zqd (by decide +kernel)) (by decide +kernel)
def Zyx : List Nat := [2,4,8,32]
def Zyy : List Nat := [1,16,64,128]
def Ztx := Zd Zig.cuts
def Zty := Zd (Zig.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztz : ZD true ZeJ ZcM Zre Zig 0 0 15 4 4 16 4369 65535 Zyx Zyy Ztx Zty := Zt ZdG Zyw (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAm : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgB : List (List Nat) := [[w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtA : Zp true ZcM 2 ZgB := Zf (nl := 0) (nx := []) (Zb ZAm 0 []) Ztz (Zq true ZcM 1) rfl rfl (by decide +kernel)
def ZBz := Zd ZgB
set_option maxRecDepth 16384 in
lemma ZBA : 1 = ZgB.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zih : ZN true ZeJ ZcM 3 := Zr ZdG ZtA (by decide +kernel)

def Zan : Nat := 175080107024450158
def Zbo : List Nat := [0,1,2,3]
def Zrg : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7),(3,2,10)]
set_option maxHeartbeats 0 in
lemma ZbG : Zu Zan Zbo Zrg = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZtB : Za true Zbo Zan (255,4,[0,1,2],false) := Ze (w := 0) ZbG ZdF Zlf (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtC : Za true Zbo Zan (43690,4,[1,2,3],true) := Ze (w := 1) ZbG ZcL ZeI (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtD : Za true Zbo Zan (61680,4,[0,1,3],false) := Ze (w := 4) ZbG ZeG ZqR (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtE : Za true Zbo Zan (3855,3,[0,1,3],false) := Ze (w := 0) ZbG ZdG Zih (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtF : Za true Zbo Zan (240,3,[0,1],false) := Ze (w := 4) ZbG ZW ZZ (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlg : List ZA := [(255,4,[0,1,2],false),(43690,4,[1,2,3],true),(61680,4,[0,1,3],false),(3855,3,[0,1,3],false),(240,3,[0,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqe : ∀ p ∈ Zlg, Za true Zbo Zan p := by
  intro p hp
  simp only [Zlg, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact ZtB
  · exact ZtC
  · exact ZtD
  · exact ZtE
  · exact ZtF
set_option maxRecDepth 16384 in
def ZAn : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(1,[]),(0,[]),(2,[]),(3,[]),(4,[])]
set_option maxRecDepth 16384 in
def Zii : ZH := (ZAn.map (ZK true Zlg),[],[[]],[1,2,3,5,6,9],[0,4,7,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyz : ZE true Zbo Zan Zii := Zx (Zs Zqe (by decide +kernel)) (by decide +kernel)
def ZyA : List Nat := [2,4,8,32,64,512]
def ZyB : List Nat := [1,16,128,256,1024,2048,4096,8192,16384,32768]
def ZtG := Zd Zii.cuts
def ZtH := Zd (Zii.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zcw : ZD true Zbo Zan Zrg Zii 6 6 1023 6 10 1024 1127000493261825 1152921504606846975 ZyA ZyB ZtG ZtH := Zt ZbG Zyz (by decide +kernel)
set_option maxRecDepth 16384 in
def ZeK : List (List Nat) := [[5,1,3,4,0,7,6,8,9,13,11,12,10,14,15,17],[16,18,19,2,29,28,26,33,23,34,30,22,24,21,25,20],[27,32,31]]
set_option maxRecDepth 16384 in
def ZgC : List (List Nat) := [[w160,w58,w43],[w58,w205,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtI : Zp true Zan 2 ZgC := Zf (nl := 0) (nx := []) (Zb ZeK 0 []) Zcw (Zq true Zan 1) rfl rfl (by decide +kernel)
def ZtJ := Zd ZgC
set_option maxRecDepth 16384 in
lemma ZtK : 2 = ZgC.length := rfl
set_option maxRecDepth 16384 in
def ZgD : List (List Nat) := [[w136,w52,w58,w5],[w52,w58,w43,w3],[w52,w2,w0,w15],[w58,w43,w3,w7],[w58,w137,w43,w3],[w58,w137,w5,w3],[w58,w43,w161,w3],[w43,w206,w0,w3],[w160,w43,w2,w0],[w160,w2,w0,w5],[0xa2a0a2a0a2a0a2a,w2,w0,w3],[w205,w2,w0,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtL : Zp true Zan 3 ZgD := Zf (nl := 2) (nx := ZtJ) (Zb ZeK 4 [22117]) Zcw ZtI ZtK rfl (by decide +kernel)
def ZtM := Zd ZgD
set_option maxRecDepth 16384 in
lemma ZtN : 12 = ZgD.length := rfl
set_option maxRecDepth 16384 in
def ZgE : List (List Nat) := [[w52,w2,w0,w5,w7],[w58,w138,w0,w5,w3],[0x22002200220022,w2,w0,w5,w3],[0x88008800880088,w2,w0,w5,w3],[w136,w52,w2,w0,w5],[w136,w58,w0,w5,w3],[w52,w58,w2,w5,w3],[w52,w138,w2,w5,w3],[w52,w43,w2,w0,w3],[w58,w43,w0,w5,w3],[w58,w43,w0,w3],[w58,w2,w5,w3,w7],[w138,w2,w5,w3,w7],[w43,w2,w0,w3,w7],[0x2a2a2a2a2a2a2a2a,w2,w0,w5,w3],[w137,w43,w2,w0,w3],[w137,w2,w0,w5,w3],[0x8a8a8a8a8a8a8a8a,w2,w0,w5,w3],[w43,w2,w0,w161,w3],[w43,w2,w0,w3,0xffa0ffa0ffa0ffa0],[w206,w2,w0,w5,w3],[w27,w2,w0,w5,w3],[w2,0xcc44cc44cc44cc44,w0,w5,w3],[w2,w0,0xcceecceecceeccee,w5,w3],[w2,w0,w161,w5,w3],[w2,w0,w15,w3],[w2,w0,w15,w3,w7],[w2,w0,w5,w3,0xff22ff22ff22ff22],[w2,w0,w5,w3,0xff88ff88ff88ff88]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtO : Zp true Zan 4 ZgE := Zf (nl := 12) (nx := ZtM) (Zb ZeK 71 [0x90e1656406132171,0x44581b0b1122a225,0x31a121b213184b38,0x300239002b0010b3,0x37270e05b33b4331,2]) Zcw ZtL ZtN rfl (by decide +kernel)
def ZtP := Zd ZgE
set_option maxRecDepth 16384 in
lemma ZtQ : 29 = ZgE.length := rfl
set_option maxRecDepth 16384 in
def ZgF : List (List Nat) := [[w136,w2,w0,w5,w3],[w52,w2,w0,w5,w3],[w191,w2,w0,w3],[w58,w2,w0,w5,w3],[w100,w2,w0,w5,w3],[w138,w2,w0,w5,w3],[w43,w2,w0,w5,w3],[w43,w2,w0,w3],[w2,w28,w0,w5,w3],[w2,w0,w5,w3,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtR : Zp true Zan 5 ZgF := Zf (nl := 29) (nx := ZtP) (Zb ZeK 175 [0x1a0e11e0ab79b844,0xbb1181b00e10e00e,0xe01b002b0b9063e0,0xe05e15e21221e060,0x1547cb432230e153,0x130b4ba0e15b3b1e,0x33230e00e322db1,0x148eb432230e151e,0xc3fb32296b0e151,0x22332e23b10e00e3,0xc42c31c30e20e033,0x2b7b42e15b1e1433,0x3e00e30e2334c134,0x1715c07b4b6b233,0x63e07c6c1e061e]) Zcw ZtO ZtQ rfl (by decide +kernel)
def ZtS := Zd ZgF
set_option maxRecDepth 16384 in
lemma ZtT : 10 = ZgF.length := rfl
set_option maxRecDepth 16384 in
def ZgG : List (List Nat) := [[w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtU : Zp true Zan 6 ZgG := Zf (nl := 10) (nx := ZtS) (Zb ZeK 23 [0x1618b172290b181a,0x2e053b8b1b222b]) Zcw ZtR ZtT rfl (by decide +kernel)
def ZBB := Zd ZgG
set_option maxRecDepth 16384 in
lemma ZBC : 1 = ZgG.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrh : ZN true Zbo Zan 7 := Zr ZbG ZtU (by decide +kernel)

def Zci : Nat := 4485090715960753726
def ZdH : List Nat := [0,1,2]
def Zri : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
lemma ZeL : Zu Zci ZdH Zri = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZtV : Za true ZdH Zci (85,3,[1,2],false) := Ze (w := 0) ZeL ZW ZZ (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlh : List ZA := [(85,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqf : ∀ p ∈ Zlh, Za true ZdH Zci p := by
  intro p hp
  simp only [Zlh, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZtV
set_option maxRecDepth 16384 in
def ZAo : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zij : ZH := (ZAo.map (ZK true Zlh),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyC : ZE true ZdH Zci Zij := Zx (Zs Zqf (by decide +kernel)) (by decide +kernel)
def ZyD : List Nat := [2,4,8,16,32]
def ZyE : List Nat := [1,64,128]
def ZtW := Zd Zij.cuts
def ZtX := Zd (Zij.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtY : ZD true ZdH Zci Zri Zij 1 1 7 5 3 8 4681 32767 ZyD ZyE ZtW ZtX := Zt ZeL ZyC (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAp : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgH : List (List Nat) := [[w2,w0,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtZ : Zp true Zci 3 ZgH := Zf (nl := 0) (nx := []) (Zb ZAp 2 [480]) ZtY (Zq true Zci 2) rfl rfl (by decide +kernel)
def ZBD := Zd ZgH
set_option maxRecDepth 16384 in
lemma ZBE : 1 = ZgH.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrj : ZN true ZdH Zci 4 := Zr ZeL ZtZ (by decide +kernel)

def Zcj : Nat := 1079191527864536826
def ZdI : List Nat := [0,1,2,3]
def Zrk : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
lemma Zik : Zu Zcj ZdI Zrk = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zua : Za true ZdI Zcj (52428,4,[0,2,3],false) := Ze (w := 2) Zik ZeL Zrj (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zli : List ZA := [(52428,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqg : ∀ p ∈ Zli, Za true ZdI Zcj p := by
  intro p hp
  simp only [Zli, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zua
set_option maxRecDepth 16384 in
def ZAq : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zil : ZH := (ZAq.map (ZK true Zli),[],[[]],[1,3,4,5,6,7,9,10,11],[0,2,8,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyF : ZE true ZdI Zcj Zil := Zx (Zs Zqg (by decide +kernel)) (by decide +kernel)
def ZyG : List Nat := [2,8,16,32,64,128,512,1024,2048]
def ZyH : List Nat := [1,4,256,4096,8192,16384,32768]
def Zub := Zd Zil.cuts
def Zuc := Zd (Zil.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zud : ZD true ZdI Zcj Zrk Zil 1 1 127 9 7 128 72624976668147841 9223372036854775807 ZyG ZyH Zub Zuc := Zt Zik ZyF (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAr : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgI : List (List Nat) := [[w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zue : Zp true Zcj 4 ZgI := Zf (nl := 0) (nx := []) (Zb ZAr 2 [1504]) Zud (Zq true Zcj 3) rfl rfl (by decide +kernel)
def ZBF := Zd ZgI
set_option maxRecDepth 16384 in
lemma ZBG : 1 = ZgI.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAs : ZN true ZdI Zcj 5 := Zr Zik Zue (by decide +kernel)

def Zck : Nat := 3237011625050123500
def ZdJ : List Nat := [0,1,2,3]
def Zrl : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
lemma ZeM : Zu Zck ZdJ Zrl = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zuf : Za true ZdJ Zck (65280,4,[0,1,2],false) := Ze (w := 8) ZeM ZaM Zbj (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlj : List ZA := [(65280,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqh : ∀ p ∈ Zlj, Za true ZdJ Zck p := by
  intro p hp
  simp only [Zlj, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zuf
set_option maxRecDepth 16384 in
def ZAt : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zim : ZH := (ZAt.map (ZK true Zlj),[],[[]],[2,3,5,6,7,10,11,13],[0,1,4,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyI : ZE true ZdJ Zck Zim := Zx (Zs Zqh (by decide +kernel)) (by decide +kernel)
def ZyJ : List Nat := [4,8,32,64,128,1024,2048,8192]
def ZyK : List Nat := [1,2,16,256,512,4096,16384,32768]
def Zug := Zd Zim.cuts
def Zuh := Zd (Zim.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zui : ZD true ZdJ Zck Zrl Zim 1 1 255 8 8 256 72340172838076673 18446744073709551615 ZyJ ZyK Zug Zuh := Zt ZeM ZyI (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAu : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgJ : List (List Nat) := [[w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuj : Zp true Zck 4 ZgJ := Zf (nl := 0) (nx := []) (Zb ZAu 2 [1504]) Zui (Zq true Zck 3) rfl rfl (by decide +kernel)
def ZBH := Zd ZgJ
set_option maxRecDepth 16384 in
lemma ZBI : 1 = ZgJ.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrm : ZN true ZdJ Zck 5 := Zr ZeM Zuj (by decide +kernel)

def ZcN : Nat := 12948046500200494
def ZeN : List Nat := [0,1,2,3]
def Zrn : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
lemma Zlk : Zu ZcN ZeN Zrn = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zro : List ZA := []
lemma Zqi : ∀ p ∈ Zro, Za true ZeN ZcN p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZAv : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zin : ZH := (ZAv.map (ZK true Zro),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyL : ZE true ZeN ZcN Zin := Zx (Zs Zqi (by decide +kernel)) (by decide +kernel)
def ZyM : List Nat := [2,4,8,32]
def ZyN : List Nat := [1,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def Zuk := Zd Zin.cuts
def Zul := Zd (Zin.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zum : ZD true ZeN ZcN Zrn Zin 0 0 4095 4 12 4096 68736258049 281474976710655 ZyM ZyN Zuk Zul := Zt Zlk ZyL (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAw : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgK : List (List Nat) := [[w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zun : Zp true ZcN 3 ZgK := Zf (nl := 0) (nx := []) (Zb ZAw 0 []) Zum (Zq true ZcN 2) rfl rfl (by decide +kernel)
def ZBJ := Zd ZgK
set_option maxRecDepth 16384 in
lemma ZBK : 1 = ZgK.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAx : ZN true ZeN ZcN 4 := Zr Zlk Zun (by decide +kernel)

def Zag : Nat := 13017994337599436
def Zat : List Nat := [0,1,2,3,4]
def Zrp : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,10,14),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
lemma ZaI : Zu Zag Zat Zrp = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zuo : Za true Zat Zag (4042322160,7,[0,1,3,4],false) := Ze (w := 4) ZaI Zjh ZwK (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zup : Za true Zat Zag (2863311530,7,[1,2,3,4],false) := Ze (w := 1) ZaI Zic ZAg (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zuq : Za true Zat Zag (1431655765,7,[1,3,2,4],false) := Ze (w := 0) ZaI ZbG Zrh (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zur : Za true Zat Zag (252645135,5,[1,0,3,4],false) := Ze (w := 0) ZaI Zik ZAs (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zus : Za true Zat Zag (16711935,5,[0,1,4,2],false) := Ze (w := 0) ZaI ZeM Zrm (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zut : Za true Zat Zag (50529027,4,[0,3,4],false) := Ze (w := 0) ZaI ZaM Zbj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zuu : Za true Zat Zag (21845,4,[1,3,2],false) := Ze (w := 0) ZaI ZdF Zlf (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zuv : Za true Zat Zag (1145324612,4,[2,3,4],true) := Ze (w := 2) ZaI ZcL ZeI (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zuw : Za true Zat Zag (4294901760,4,[0,1,2,3],false) := Ze (w := 16) ZaI Zlk ZAx (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zux : Za true Zat Zag (16711680,3,[0,1,2],false) := Ze (w := 16) ZaI ZdG Zih (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zll : List ZA := [(4042322160,7,[0,1,3,4],false),(2863311530,7,[1,2,3,4],false),(1431655765,7,[1,3,2,4],false),(252645135,5,[1,0,3,4],false),(16711935,5,[0,1,4,2],false),(50529027,4,[0,3,4],false),(21845,4,[1,3,2],false),(1145324612,4,[2,3,4],true),(4294901760,4,[0,1,2,3],false),(16711680,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqj : ∀ p ∈ Zll, Za true Zat Zag p := by
  intro p hp
  simp only [Zll, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Zuo
  · exact Zup
  · exact Zuq
  · exact Zur
  · exact Zus
  · exact Zut
  · exact Zuu
  · exact Zuv
  · exact Zuw
  · exact Zux
set_option maxRecDepth 16384 in
def ZAy : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,1)]),(0,[]),(1,[]),(2,[]),(1,[(0,0,1)]),(2,[(0,0,2)]),(3,[]),(1,[(0,0,1),(1,2,4)]),(2,[(0,0,2),(1,1,4)]),(0,[(1,1,2)]),(4,[(0,1,3)]),(5,[]),(6,[(0,0,2)]),(0,[(3,1,2)]),(0,[(1,2,3),(3,1,4)]),(2,[(0,0,2),(1,1,4),(3,3,5)]),(2,[(0,0,2),(2,1,4)]),(1,[(0,0,1),(2,2,4)]),(1,[(0,0,1),(1,3,4)]),(2,[(0,0,2),(1,3,4)]),(2,[(0,0,2),(1,0,1)]),(1,[(0,0,1),(1,0,2)]),(1,[(0,0,1),(2,3,4)]),(7,[]),(1,[(2,0,2),(0,0,1)]),(2,[(2,0,1),(0,0,2)]),(2,[(2,0,1),(0,0,2),(1,1,3)]),(2,[(2,0,1),(0,0,2),(1,1,3),(3,5,6)]),(1,[(0,2,3),(0,0,1)]),(1,[(0,0,1),(0,2,3)]),(0,[(0,2,3)]),(1,[(0,0,1),(0,2,3),(1,4,5)]),(0,[(0,0,1),(0,2,3),(1,1,5)]),(1,[(1,2,3),(0,0,1)]),(2,[(1,1,3),(0,0,2)]),(1,[(0,0,1),(1,2,3)]),(2,[(0,0,2),(1,1,3)]),(2,[(0,0,2),(1,1,3),(0,4,5)]),(1,[(0,0,1),(1,2,3),(0,4,5)]),(1,[(0,0,1),(1,2,3),(3,4,5)]),(2,[(0,0,2),(1,1,3),(3,4,5)]),(1,[(2,2,3),(0,0,1)]),(2,[(2,1,3),(0,0,2)]),(0,[(2,2,3)]),(1,[(3,2,3),(0,0,1)]),(0,[(3,2,3)]),(1,[(0,0,2)]),(4,[]),(2,[(0,0,1)]),(2,[(0,0,1),(1,3,4)]),(1,[(0,0,2),(1,3,4)]),(0,[(0,1,2),(1,3,4)]),(6,[]),(1,[(1,0,2)]),(1,[(2,0,3),(1,0,2)]),(1,[(1,0,2),(0,1,4)]),(0,[(1,1,2),(2,3,4)]),(8,[]),(9,[]),(1,[(2,0,2)]),(2,[(2,0,1)]),(2,[(2,0,1),(1,1,3)]),(0,[(2,1,2)]),(1,[(3,0,2),(2,1,4)]),(1,[(3,0,2)]),(1,[(0,0,3)]),(1,[(0,0,3),(1,2,4)]),(0,[(0,1,3),(1,2,4)]),(1,[(1,0,3)]),(0,[(1,1,3)]),(1,[(1,0,3),(0,1,4)]),(1,[(2,0,3)]),(2,[(2,0,3)]),(1,[(3,0,3),(2,1,4)]),(1,[(3,0,3),(1,2,4)]),(1,[(3,0,3)]),(0,[(3,1,3)]),(1,[(0,2,3)]),(1,[(1,2,3)]),(2,[(1,1,3)]),(0,[(1,2,3)]),(2,[(1,1,3),(0,0,4)]),(1,[(1,2,3),(0,0,4)]),(0,[(1,2,3),(0,1,4)]),(1,[(1,2,3),(3,0,4),(2,1,5)]),(1,[(1,2,3),(3,0,4)]),(6,[(0,1,2)]),(1,[(0,0,1),(1,2,3),(0,1,5)]),(1,[(1,2,3),(0,1,4)]),(2,[(1,1,3),(0,2,4)]),(2,[(1,1,3),(0,2,4),(2,0,5)]),(1,[(1,2,3),(0,1,4),(2,0,5)]),(1,[(2,2,3)]),(2,[(2,1,3)]),(1,[(3,2,3)])]
set_option maxRecDepth 16384 in
def Zio : ZH := (ZAy.map (ZK true Zll),[],[[]],[2,3,6,7,8,9,10,11,12,13,17,18,19,21],[0,1,4,5,14,15,16,20,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyO : ZE true Zat Zag Zio := Zx (Zs Zqj (by decide +kernel)) (by decide +kernel)
def ZyP : List Nat := [4,8,64,128,256,512,1024,2048,4096,8192,131072,262144,524288,2097152]
def ZyQ : List Nat := [1,2,16,32,16384,32768,65536,1048576,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def Zuy := Zd Zio.cuts
def Zuz := Zd (Zio.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zcx : ZD true Zat Zag Zrp Zio 95 95 262143 14 18 262144 (ofL [18014467229220865,281476050456576,4398063288384,18014467229220865]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) ZyP ZyQ Zuy Zuz := Zt ZaI ZyO (by decide +kernel)
set_option maxRecDepth 16384 in
def ZeO : List (List Nat) := [[11,23,52,47,58,10,12,9,5,4,6,45,43,79,80,30],[1,14,69,93,3,13,89,71,92,59,21,57,78,76,68,94],[65,20,33,48,44,72,60,64,75,24,95,96,46,97,100,99],[98,41,34,88,55,39,25,8,19,77,2,40,42,17,22,49],[53,101,102,103,106,104,105,7,18,107,16,73,74,66,50,83],[56,31,32,28,110,109,111,108,112,113,70,0,26,54,120,61],[121,123,126,35,117,119,118,125,124,122,114,115,81,116,67,51],[27,37,38,86,87,15,90,91,84,62,29,36,85,63,82,127],[128,129]]
set_option maxRecDepth 16384 in
def ZgL : List (List Nat) := [[w139,w124,w2,w0,w20],[w2,w0,w125,w103,w20],[w52,w126,w2,w3,w1],[w207,w2,w28,w7,w1],[w208,w162,w2,w3,w1],[w126,w2,w3,w7,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuA : Zp true Zag 4 ZgL := Zf (nl := 0) (nx := []) (Zb ZeO 3 [343978]) Zcx (Zq true Zag 3) rfl rfl (by decide +kernel)
def ZuB := Zd ZgL
set_option maxRecDepth 16384 in
lemma ZuC : 6 = ZgL.length := rfl
set_option maxRecDepth 16384 in
def ZgM : List (List Nat) := [[w52,w63,w2,w28,w3,w1],[w52,w2,w28,w3,w1,w20],[w63,w2,w28,w3,w7,w1],[w2,0xc0c0c000c0c0c000,w0,w3,w1,w20],[w2,w28,w0,w3,w1,0xffffffc0ffffffc0],[w2,w28,w3,w7,w1,w20],[w163,w2,w28,w0,w125,w1],[w63,w2,w28,w0,w3,w103],[w63,w2,w0,w15,w3,w1],[w162,w2,w0,w42,w3,w1],[w139,w124,w2,w0,w3,w1],[w139,w2,w28,w0,w1,w20],[w124,w2,w28,w0,w3,w20],[w124,w2,w28,w3,w7,w1],[w2,w28,w0,w3,w103,w20],[w2,w28,w0,w125,w1,w20],[w2,w28,w3,w7,w1,w103],[w2,w0,w15,w3,w1,w20],[w2,w0,w3,w125,w1,w103],[0xffc00000ffc0,w2,w28,w0,w3,w1],[w207,w2,w28,w0,w3,w1],[w208,w2,w0,w3,w1,w20],[w126,w2,w28,w0,w3,w1],[w126,w2,w0,w3,w1],[w126,w2,w0,w3,w1,w20],[w2,w28,0xc0c0ffc0c0c0ffc0,w0,w3,w1],[w2,w28,0xc0ffc0c0c0ffc0c0,w0,w3,w1],[w2,w28,w0,w3,0xff3fff00ff3fff00,w1],[w2,w28,w0,w3,w209,w1],[w2,w28,w0,w3,w1,0xffff3f00ffff3f00],[w2,0xc0c0c0f0c0c0c0f0,w0,w3,w1,w20],[w2,w0,w3,w209,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuD : Zp true Zag 5 ZgM := Zf (nl := 6) (nx := ZuB) (Zb ZeO 131 [0xc2d0ec12f12f5ec1,0xc6b986b73f63ffb6,0x83f9d1a0053d0fb6,0xc006b4d41f41f93f,0xdaa0dfb6cafcafcf,0xf09d15d50fb6caa0,0x8a3f05896650d051,0x4d0c3fb3f6b6b5d9,0xd00ad00f00fadad6,0x3dad00f00fad00fa,0x98960119ad00f02d,0xb980571f69661f6b,0x1f55661f6b0d3f16,0xe6571f71f1e50e66,0]) Zcx ZuA ZuC rfl (by decide +kernel)
def ZuE := Zd ZgM
set_option maxRecDepth 16384 in
lemma ZuF : 32 = ZgM.length := rfl
set_option maxRecDepth 16384 in
def ZgN : List (List Nat) := [[w210,w2,w5,w3,w7,w1],[w163,w2,w28,w0,w3,w1],[w52,w63,w2,w0,w5,w3,w1],[w52,w2,w28,w3,w1],[w52,w2,w0,w5,w3,w1,w20],[w52,w2,w5,w3,w1,w9],[w63,w2,w28,w0,w3,w1],[w63,w2,w0,w5,w3,w7,w1],[w2,w28,w0,w22,w3,w1],[w2,w28,w0,w3,w1,w20],[w2,w28,w3,w7,w1],[w2,w0,w5,w3,w7,w1,w20],[0xffcc0000ffcc,w2,w0,w5,w3,w1],[0xcccccc00cccccc,w2,w5,w3,w1],[0xf0f0f000f0f0f0,w2,w0,w3,w1],[0xff00cc00ff00cc,w2,w0,w5,w3,w1],[w162,w2,w0,w5,w3,w1,w20],[w139,w2,w28,w0,w3,w1],[w124,w2,w28,w0,w3,w1],[w2,w28,w0,w3,w125,w1],[w2,w28,w0,w3,w1,w103],[w2,0xc0c0f0f0c0c0f0f0,w0,w3,w1],[w2,0xc0f0c0f0c0f0c0f0,w0,w3,w1],[w2,w91,w0,w5,w3,w1,w20],[w2,w0,w15,w3,w1],[w2,w0,0xf0f0c0c0f0f0c0c0,w3,w1],[w2,w0,w42,w3,w1],[w2,w0,w42,w3,w1,w20],[w2,w0,w5,w3,0xff00ffccff00ffcc,w1],[w2,w0,w5,w3,w204,w1],[w2,w0,w5,w3,w26,w1],[w2,w0,w5,w3,w1,0xffff00ccffff00cc],[w2,w0,w5,w3,w1,0xffff3300ffff3300],[w2,w0,w5,w3,w1,w127],[w2,w5,w3,w13,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuG : Zp true Zag 6 ZgN := Zf (nl := 32) (nx := ZuE) (Zb ZeO 693 [0x2f1e122f0e1052e0,0xe10f2e6d6600112,0xe50050e1500532f0,0xf5510f6d10f6d7c0,0x63e560f1b1b6d10,0x3fc44ec16469c144,0x4ebd1eec7e06cbe0,0x2427cfc50d57e0ec,0xdec42f42f10c0c2,0x4e400e40e0e3f010,0xf62e9c6c662e41e0,0x69c557c601100652,0x670f0b0b0e69c69c,0x11044fb16566fc2d,0x1f460b80f32d69c0,0xc581f81f1e6f3f68,0xf562f04b4b660e56,0x3e50501515505072,0xf04f82f7d7c0e656,0x7c2e7d7c7c7d7d82,0xfa1f90f91f6b6b7c,0xfa2f92f04d05d0e0,0xe656510100d3db2,0xe1fbfb1e6c1efb55,0xb1f01ab15070fba,0xc1e12d53d50e0c1f,0x706bd1f103dfb127,0x10e94410c0c00c23,0x144113e405b5b04e,0x3e306fe0441e141e,0xe306fe01e45e03e2,0x9941e11e45e03e23,0x1e4114e45b5b02e1,0xf10c2f6b7c2441e1,0x2e20f6ba0f0c0c14,0xf53e07750050ef0f,0x20ff0f551e065d2,0xf0e055b0f0ea50e,0xf52e062e30f86659,0xe00e630f3e056e2,0xe0f0e0c1faa66b0f,0xec0f0ecdc0f1e06,0xe1f0e53e0c0f1ecd,0xf91f0e02e72e0700,0xdd0f1e06f2f4d660,0xd0f2eddd0fd0fddd,0x1f0e62eae1f00d0f,0x3f54d570fa1f4e0b,0xe05e21e01f9e0aa0,0xf2e11e39e11e204f,0x7c1e31e01e3de024,0xc6b6b5d34f13f13f,0xe11e9d9e041f00c0,0x80f5d1f504fe09d4,0x1f1f4e1f1ff1f9e1,0xb1e8d7e01e4be07e,0xb8d1e404fe08d4eb,0x3f5d8d8d3ebb1e4b,0x5e40e6ba0f0c0c02,0xe00e41419490e400,0x5e111f11f0e13e4d,0x5b046e12211f11f,0xe221f004e251f51f,0xe0225e02e20e21f0,0x11e4005e233f33f5,0x4115e4be09494414,0x2e1440e1943e11e,0x1f40f33005e45b44,0x31f31f2e40f31f3,0x15e343f43fbe0330,0x23e11e328e11e33e,0x1e15e31e]) Zcx ZuD ZuF rfl (by decide +kernel)
def ZuH := Zd ZgN
set_option maxRecDepth 16384 in
lemma ZuI : 35 = ZgN.length := rfl
set_option maxRecDepth 16384 in
def ZgO : List (List Nat) := [[w210,w2,w0,w5,w3,w1],[w163,w2,w0,w5,w3,w1],[w52,w2,w0,w5,w3,w1],[w63,w2,w0,w5,w3,w1],[w121,w2,w0,w5,w3,w1],[w122,w2,w0,w5,w3,w1],[w2,w28,w0,w3,w1],[w2,w40,w0,w5,w3,w1],[w2,w24,w0,w5,w3,w1],[w2,w0,w5,w22,w3,w1],[w2,w0,w5,w3,w7,w1],[w2,w0,w5,w3,w1,w9],[w2,w0,w5,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuJ : Zp true Zag 7 ZgO := Zf (nl := 35) (nx := ZuH) (Zb ZeO 468 [0xe062fbe00eac6ecb,0x4eac1ecb5e02e130,0xe45e026e0fc5e0cb,0xe310e30e8b6edb1,0x8b1edb1c2e35e1b0,0xb0d1bdb2e8b1e35e,0x5e1b20c0c21e31e1,0x1ae00ebc6eeb23e3,0xeeb7e020e072f0e0,0x38e05d0e0eb4ebc1,0xe22d34d38e03d00,0xe0b00e210e25e4c8,0xc5e24c4c2e21c225,0x41e0b60f0b5e24c4,0x2e25e0b1e242d70f,0x2eab4e18116ecc23,0x120e144f3e392f01,0xe139e1cc2e11e39e,0x5edc80e11e35eab1,0xf0e123f012e2c4e1,0xdcdc7e12e230e1d2,0xe91e25e2c2de15e2,0xf94e8991e8991e81,0x3fad1faf2fa0e02,0x1015d0b0f10e1fa,0x5e1d60f0da0f80f1,0x1d2e8c3e35e03e8c,0x5e020e054f1e3ae0,0x805e5c1e39e02e3,0xc2f9e07e21e5c9e,0x25e02e29e00e130e,0x3820eed8e21eed1e,0xe21e4b80f4b3e25e,0x23e3c1f20264f210,0xe37e4ba1f22e4b4e,0x50f50f9e12e23222,0x50f4e1810e50f4e1,0x1fc8e134e1b0f711,0xf30e09e7a2f13e7,0xbe1e0f0e12170f39,0xe3c810e3c4e13c3c,0xe7b4e120e13d7e15,0x2e132e45e7b32f17,0x1c5e2b1e1c0e091f,0x1c5e2b0e1c4e2b1c,0xd90f41e3ba0f3b1c,0x1f04140b2f244244,0x5e3b52fe2f7e3b1b,0xe32e233233]) Zcx ZuG ZuI rfl (by decide +kernel)
def ZuK := Zd ZgO
set_option maxRecDepth 16384 in
lemma ZuL : 13 = ZgO.length := rfl
set_option maxRecDepth 16384 in
def ZgP : List (List Nat) := [[w2,w0,w5,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuM : Zp true Zag 8 ZgP := Zf (nl := 13) (nx := ZuK) (Zb ZeO 27 [0x4e9bfdfd5e9b1efd,0xf70f1e5b60f5bfd,0xb3dfc90f80f4d2db,0x5d0de0fa0f5e5]) Zcx ZuJ ZuL rfl (by decide +kernel)
def ZBL := Zd ZgP
set_option maxRecDepth 16384 in
lemma ZBM : 1 = ZgP.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAz : ZN true Zat Zag 9 := Zr ZaI ZuM (by decide +kernel)

def Zba : Nat := 574780672900204538
def ZbH : List Nat := [0,1,2,3]
def Zrq : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
lemma Zcl : Zu Zba ZbH Zrq = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZuN : Za true ZbH Zba (3855,4,[0,3,1],false) := Ze (w := 0) Zcl ZdF Zlf (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuO : Za true ZbH Zba (13107,4,[0,2,3],false) := Ze (w := 0) Zcl ZeL Zrj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuP : Za true ZbH Zba (52428,4,[0,2,3],false) := Ze (w := 2) Zcl Zdy ZkV (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuQ : Za true ZbH Zba (4369,3,[2,3],false) := Ze (w := 0) Zcl ZW ZZ (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlm : List ZA := [(3855,4,[0,3,1],false),(13107,4,[0,2,3],false),(52428,4,[0,2,3],false),(4369,3,[2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqk : ∀ p ∈ Zlm, Za true ZbH Zba p := by
  intro p hp
  simp only [Zlm, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ZuN
  · exact ZuO
  · exact ZuP
  · exact ZuQ
set_option maxRecDepth 16384 in
def ZAA : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[])]
set_option maxRecDepth 16384 in
def Zip : ZH := (ZAA.map (ZK true Zlm),[],[[]],[1,3,4,5,6,7,8,9,10],[0,2,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyR : ZE true ZbH Zba Zip := Zx (Zs Zqk (by decide +kernel)) (by decide +kernel)
def ZyS : List Nat := [2,8,16,32,64,128,256,512,1024]
def ZyT : List Nat := [1,4,2048,4096,8192,16384,32768]
def ZuR := Zd Zip.cuts
def ZuS := Zd (Zip.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuT : ZD true ZbH Zba Zrq Zip 4 4 127 9 7 128 72624976668147841 9223372036854775807 ZyS ZyT ZuR ZuS := Zt Zcl ZyR (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAB : List (List Nat) := [[3,0,1,2]]
set_option maxRecDepth 16384 in
def ZgQ : List (List Nat) := [[w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuU : Zp true Zba 5 ZgQ := Zf (nl := 0) (nx := []) (Zb ZAB 13 [0x32e21e13e01e15e0,481]) ZuT (Zq true Zba 4) rfl rfl (by decide +kernel)
def ZBN := Zd ZgQ
set_option maxRecDepth 16384 in
lemma ZBO : 1 = ZgQ.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrr : ZN true ZbH Zba 6 := Zr Zcl ZuU (by decide +kernel)

def Zbb : Nat := 465566715463730806
def Zcm : List Nat := [0,1,2,3]
def Zrs : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
lemma ZcO : Zu Zbb Zcm Zrs = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZuV : Za true Zcm Zbb (13107,3,[0,2,3],false) := Ze (w := 0) ZcO ZdG Zih (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuW : Za true Zcm Zbb (21845,3,[1,2,3],false) := Ze (w := 0) ZcO ZdG Zih (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuX : Za true Zcm Zbb (15,3,[0,1],false) := Ze (w := 0) ZcO ZW ZZ (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zln : List ZA := [(13107,3,[0,2,3],false),(21845,3,[1,2,3],false),(15,3,[0,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zql : ∀ p ∈ Zln, Za true Zcm Zbb p := by
  intro p hp
  simp only [Zln, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ZuV
  · exact ZuW
  · exact ZuX
set_option maxRecDepth 16384 in
def ZAC : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
def Ziq : ZH := (ZAC.map (ZK true Zln),[],[[]],[1,2,4,5,6,9,10],[0,3,7,8,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyU : ZE true Zcm Zbb Ziq := Zx (Zs Zql (by decide +kernel)) (by decide +kernel)
def ZyV : List Nat := [2,4,16,32,64,512,1024]
def ZyW : List Nat := [1,8,128,256,2048,4096,8192,16384,32768]
def ZuY := Zd Ziq.cuts
def ZuZ := Zd (Ziq.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zkl : ZD true Zcm Zbb Zrs Ziq 3 3 511 7 9 512 18049651735527937 9223372036854775807 ZyV ZyW ZuY ZuZ := Zt ZcO ZyU (by decide +kernel)
set_option maxRecDepth 16384 in
def Zrt : List (List Nat) := [[2,0,3,1]]
set_option maxRecDepth 16384 in
def ZgR : List (List Nat) := [[w2,w0,w21,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zva : Zp true Zbb 4 ZgR := Zf (nl := 0) (nx := []) (Zb Zrt 1 [1]) Zkl (Zq true Zbb 3) rfl rfl (by decide +kernel)
def Zvb := Zd ZgR
set_option maxRecDepth 16384 in
lemma Zvc : 1 = ZgR.length := rfl
set_option maxRecDepth 16384 in
def ZgS : List (List Nat) := [[w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvd : Zp true Zbb 5 ZgS := Zf (nl := 1) (nx := Zvb) (Zb Zrt 6 [0x4fe01321]) Zkl Zva Zvc rfl (by decide +kernel)
def ZBP := Zd ZgS
set_option maxRecDepth 16384 in
lemma ZBQ : 1 = ZgS.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zru : ZN true Zcm Zbb 6 := Zr ZcO Zvd (by decide +kernel)

def Zau : Nat := 465835563236653818
def Zbc : List Nat := [0,1,2,3,4]
def Zrv : List (Nat × Nat × Nat) := [(0,0,1),(1,16,18),(2,0,4),(3,20,28),(4,2,18)]
set_option maxHeartbeats 0 in
lemma ZbI : Zu Zau Zbc Zrv = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zve : Za true Zbc Zau (4278255360,6,[0,1,2,4],false) := Ze (w := 8) ZbI Zcd ZkZ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvf : Za true Zbc Zau (3435973836,6,[2,3,0,4],false) := Ze (w := 2) ZbI Zcl Zrr (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvg : Za true Zbc Zau (1431655765,5,[1,2,4,3],false) := Ze (w := 0) ZbI ZeM Zrm (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvh : Za true Zbc Zau (983055,4,[0,1,4],false) := Ze (w := 0) ZbI ZdA ZkX (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvi : Za true Zbc Zau (983040,3,[0,1],false) := Ze (w := 16) ZbI ZW ZZ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvj : Za true Zbc Zau (4294901760,6,[0,1,2,3],false) := Ze (w := 16) ZbI ZcO Zru (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlo : List ZA := [(4278255360,6,[0,1,2,4],false),(3435973836,6,[2,3,0,4],false),(1431655765,5,[1,2,4,3],false),(983055,4,[0,1,4],false),(983040,3,[0,1],false),(4294901760,6,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqm : ∀ p ∈ Zlo, Za true Zbc Zau p := by
  intro p hp
  simp only [Zlo, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Zve
  · exact Zvf
  · exact Zvg
  · exact Zvh
  · exact Zvi
  · exact Zvj
set_option maxRecDepth 16384 in
def ZAD : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(1,[(1,0,2)]),(3,[]),(0,[(1,0,2)]),(4,[]),(1,[(0,0,1),(1,0,2)]),(2,[(2,1,3)]),(5,[]),(1,[(0,0,1)])]
set_option maxRecDepth 16384 in
def Zir : ZH := (ZAD.map (ZK true Zlo),[],[[]],[1,3,4,5,6,7,9,11,12,13,14,15,17,18,20,21,22,25,26],[0,2,8,10,16,19,23,24,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyX : ZE true Zbc Zau Zir := Zx (Zs Zqm (by decide +kernel)) (by decide +kernel)
def ZyY : List Nat := [2,8,16,32,64,128,512,2048,4096,8192,16384,32768,131072,262144,1048576,2097152,4194304,33554432,67108864]
def ZyZ : List Nat := [1,4,256,1024,65536,524288,8388608,16777216,134217728,268435456,536870912,1073741824,2147483648]
def Zvk := Zd Zir.cuts
def Zvl := Zd (Zir.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZgT : ZD true Zbc Zau Zrv Zir 11 11 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) ZyY ZyZ Zvk Zvl := Zt ZbI ZyX (by decide +kernel)
set_option maxRecDepth 16384 in
def Zlp : List (List Nat) := [[6,9,1,4,3,0,2,10,5,11,7,8,12]]
set_option maxRecDepth 16384 in
def ZgU : List (List Nat) := [[w2,w0,w6,w71,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvm : Zp true Zau 5 ZgU := Zf (nl := 0) (nx := []) (Zb Zlp 7 [0xb8e0aa]) ZgT (Zq true Zau 4) rfl rfl (by decide +kernel)
def Zvn := Zd ZgU
set_option maxRecDepth 16384 in
lemma Zvo : 1 = ZgU.length := rfl
set_option maxRecDepth 16384 in
def ZgV : List (List Nat) := [[w2,w0,w6,w5,w1],[w2,w0,w5,w71,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvp : Zp true Zau 6 ZgV := Zf (nl := 1) (nx := Zvn) (Zb Zlp 27 [0xe64412fe095e31e7,0xe093360e03e44e00,0x3e01e85]) ZgT Zvm Zvo rfl (by decide +kernel)
def Zvq := Zd ZgV
set_option maxRecDepth 16384 in
lemma Zvr : 2 = ZgV.length := rfl
set_option maxRecDepth 16384 in
def ZgW : List (List Nat) := [[w2,w0,w5,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvs : Zp true Zau 7 ZgW := Zf (nl := 2) (nx := Zvq) (Zb Zlp 21 [0x21e10e53361b61e2,0x7e11e5952e16e]) ZgT Zvp Zvr rfl (by decide +kernel)
def ZBR := Zd ZgW
set_option maxRecDepth 16384 in
lemma ZBS : 1 = ZgW.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAE : ZN true Zbc Zau 8 := Zr ZbI Zvs (by decide +kernel)

def ZcP : Nat := 9845019008500271264
def ZeP : List Nat := [0,1,2,3]
def Zrw : List (Nat × Nat × Nat) := [(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
lemma Zis : Zu ZcP ZeP Zrw = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zrx : List ZA := []
lemma Zqn : ∀ p ∈ Zrx, Za true ZeP ZcP p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZAF : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zit : ZH := (ZAF.map (ZK true Zrx),[],[[]],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zza : ZE true ZeP ZcP Zit := Zx (Zs Zqn (by decide +kernel)) (by decide +kernel)
def Zzb : List Nat := [32,128,2048,32768]
def Zzc : List Nat := [1,2,4,8,16,64,256,512,1024,4096,8192,16384]
def Zvt := Zd Zit.cuts
def Zvu := Zd (Zit.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvv : ZD true ZeP ZcP Zrw Zit 0 0 4095 4 12 4096 68736258049 281474976710655 Zzb Zzc Zvt Zvu := Zt Zis Zza (by decide +kernel)
set_option maxRecDepth 16384 in
def ZAG : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgX : List (List Nat) := [[w2,w0,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvw : Zp true ZcP 3 ZgX := Zf (nl := 0) (nx := []) (Zb ZAG 0 []) Zvv (Zq true ZcP 2) rfl rfl (by decide +kernel)
def ZBT := Zd ZgX
set_option maxRecDepth 16384 in
lemma ZBU : 1 = ZgX.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zry : ZN true ZeP ZcP 4 := Zr Zis Zvw (by decide +kernel)

def ZaJ : Nat := 12144234299596012736
def Zbp : List Nat := [0,1,2,3,4]
def Zrz : List (Nat × Nat × Nat) := [(0,18,19),(1,4,6),(2,2,6),(3,2,10),(4,3,19)]
set_option maxHeartbeats 0 in
lemma Zcn : Zu ZaJ Zbp Zrz = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zvx : Za true Zbp ZaJ (252645135,4,[1,0,3,4],false) := Ze (w := 0) Zcn Zis Zry (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvy : Za true Zbp ZaJ (202116108,3,[0,3,4],false) := Ze (w := 2) Zcn Zbx Zcs (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvz : Za true Zbp ZaJ (16711935,4,[1,0,2,4],false) := Ze (w := 0) Zcn Zis Zry (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvA : Za true Zbp ZaJ (13369548,3,[0,2,4],false) := Ze (w := 2) Zcn Zbx Zcs (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvB : Za true Zbp ZaJ (21845,4,[1,2,3],false) := Ze (w := 0) Zcn ZcL ZeI (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zlq : List ZA := [(252645135,4,[1,0,3,4],false),(202116108,3,[0,3,4],false),(16711935,4,[1,0,2,4],false),(13369548,3,[0,2,4],false),(21845,4,[1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zqo : ∀ p ∈ Zlq, Za true Zbp ZaJ p := by
  intro p hp
  simp only [Zlq, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact Zvx
  · exact Zvy
  · exact Zvz
  · exact ZvA
  · exact ZvB
set_option maxRecDepth 16384 in
def ZAH : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
set_option maxRecDepth 16384 in
def Ziu : ZH := (ZAH.map (ZK true Zlq),[],[[]],[6,7,10,11,12,13,14,15,19,23,27,29,31],[0,1,2,3,4,5,8,9,16,17,18,20,21,22,24,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zzd : ZE true Zbp ZaJ Ziu := Zx (Zs Zqo (by decide +kernel)) (by decide +kernel)
def Zze : List Nat := [64,128,1024,2048,4096,8192,16384,32768,524288,8388608,134217728,536870912,2147483648]
def Zzf : List Nat := [1,2,4,8,16,32,256,512,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,1073741824]
def ZvC := Zd Ziu.cuts
def ZvD := Zd (Ziu.kws.map Zv)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zkm : ZD true Zbp ZaJ Zrz Ziu 5 5 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) Zze Zzf ZvC ZvD := Zt Zcn Zzd (by decide +kernel)
set_option maxRecDepth 16384 in
def ZrA : List (List Nat) := [[4,1,3,0,2,5]]
set_option maxRecDepth 16384 in
def ZgY : List (List Nat) := [[w2,w0,w5,w3,w39,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvE : Zp true ZaJ 5 ZgY := Zf (nl := 0) (nx := []) (Zb ZrA 1 [3]) Zkm (Zq true ZaJ 4) rfl rfl (by decide +kernel)
def ZvF := Zd ZgY
set_option maxRecDepth 16384 in
lemma ZvG : 1 = ZgY.length := rfl
set_option maxRecDepth 16384 in
def ZgZ : List (List Nat) := [[w2,w0,w5,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvH : Zp true ZaJ 6 ZgZ := Zf (nl := 1) (nx := ZvF) (Zb ZrA 14 [0x541e01e21e100fe0,385091]) Zkm ZvE ZvG rfl (by decide +kernel)
def ZBV := Zd ZgZ
set_option maxRecDepth 16384 in
lemma ZBW : 1 = ZgZ.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZAI : ZN true Zbp ZaJ 7 := Zr Zcn ZvH (by decide +kernel)

def Zh : Nat := 18216181103871868979
set_option maxHeartbeats 0 in
lemma Zkn : Zh < 2 ^ 64 := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zko : ZaQ Zh stop_T = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZvI : Za true stop_R stop_T (6148914691236517205,9,[5,3,2,1,4],false) := Ze (w := 0) stop_B ZaI ZAz (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvJ : Za true stop_R stop_T (12297829382473034410,8,[1,4,3,2,5],false) := Ze (w := 1) stop_B ZbI ZAE (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvK : Za true stop_R stop_T (3472328296227680304,7,[4,0,3,5],false) := Ze (w := 4) stop_B ZbR ZxO (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvL : Za true stop_R stop_T (2814749767761920,3,[1,5],false) := Ze (w := 17) stop_B ZW ZZ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvM : Za true stop_R stop_T (5787213825698693120,6,[1,3,4],false) := Ze (w := 36) stop_B Zcr Zjf (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvN : Za true stop_R stop_T (4222189076152335,6,[0,5,1,4],false) := Ze (w := 0) stop_B ZcJ ZqW (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvO : Za true stop_R stop_T (2314850209007403008,3,[3,5],false) := Ze (w := 21) stop_B ZW ZZ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvP : Za true stop_R stop_T (1426085120,4,[1,2,4],true) := Ze (w := 8) stop_B ZcL ZeI (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvQ : Za true stop_R stop_T (1157442765139738624,3,[3,4],false) := Ze (w := 36) stop_B ZW ZZ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZvR : Za true stop_R stop_T (263882790727680,3,[5,1,0],true) := Ze (w := 12) stop_B Zbx Zcs (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqp : Za true stop_R stop_T (17361641481138401520,10,[0,1,4,3,5],false) := Ze (w := 4) stop_B ZU ZqZ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqq : Za true stop_R stop_T (20560,3,[1,3],false) := Ze (w := 4) stop_B ZW ZZ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqr : Za true stop_R stop_T (1431655765,7,[3,1,2,4],false) := Ze (w := 0) stop_B ZbG Zrh (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqs : Za true stop_R stop_T (12297641735351828480,6,[3,2,1,5],false) := Ze (w := 17) stop_B Zcl Zrr (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqt : Za true stop_R stop_T (2814792716779520,3,[1,4],false) := Ze (w := 33) stop_B ZW ZZ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqu : Za true stop_R stop_T (18374966859414961920,7,[5,2,1,4,0],true) := Ze (w := 8) stop_B Zcn ZAI (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqv : Za true stop_R stop_T (11574427654092267680,6,[1,4,3,5],false) := Ze (w := 5) stop_B Zcd ZkZ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqw : Za true stop_R stop_T (1407396358717445,4,[5,1,4],false) := Ze (w := 0) stop_B ZaM Zbj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqx : Za true stop_R stop_T (264913582878960,6,[1,0,3,5],false) := Ze (w := 4) stop_B Zdf Zxj (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqy : Za true stop_R stop_T (3458817291183992832,3,[5,4,0],true) := Ze (w := 12) stop_B Zbx Zcs (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zqz : Za true stop_R stop_T (252641280,3,[0,3,1],false) := Ze (w := 16) stop_B Zbx Zcs (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZqA : Za true stop_R stop_T (264913582817280,4,[1,0,3],false) := Ze (w := 36) stop_B Zjo Zxq (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZqB : Za true stop_R stop_T (12297829379609722880,6,[1,4,3,2],false) := Ze (w := 33) stop_B ZcO Zru (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZqC : Za true stop_R stop_T (6124988951712235520,4,[1,2,4],true) := Ze (w := 40) stop_B ZcL ZeI (by decide +kernel)
set_option maxRecDepth 16384 in
def Zlr : List ZA := [(6148914691236517205,9,[5,3,2,1,4],false),(12297829382473034410,8,[1,4,3,2,5],false),(3472328296227680304,7,[4,0,3,5],false),(2814749767761920,3,[1,5],false),(5787213825698693120,6,[1,3,4],false),(4222189076152335,6,[0,5,1,4],false),(2314850209007403008,3,[3,5],false),(1426085120,4,[1,2,4],true),(1157442765139738624,3,[3,4],false),(263882790727680,3,[5,1,0],true),(17361641481138401520,10,[0,1,4,3,5],false),(20560,3,[1,3],false),(1431655765,7,[3,1,2,4],false),(12297641735351828480,6,[3,2,1,5],false),(2814792716779520,3,[1,4],false),(18374966859414961920,7,[5,2,1,4,0],true),(11574427654092267680,6,[1,4,3,5],false),(1407396358717445,4,[5,1,4],false),(264913582878960,6,[1,0,3,5],false),(3458817291183992832,3,[5,4,0],true),(252641280,3,[0,3,1],false),(264913582817280,4,[1,0,3],false),(12297829379609722880,6,[1,4,3,2],false),(6124988951712235520,4,[1,2,4],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZqD : ∀ p ∈ Zlr, Za true stop_R stop_T p := by
  intro p hp
  simp only [Zlr, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ZvI
  · exact ZvJ
  · exact ZvK
  · exact ZvL
  · exact ZvM
  · exact ZvN
  · exact ZvO
  · exact ZvP
  · exact ZvQ
  · exact ZvR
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
set_option maxRecDepth 16384 in
def ZAJ : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[(1,0,1)]),(0,[(1,1,3)]),(1,[(1,0,2)]),(5,[]),(2,[(0,1,2)]),(6,[]),(7,[]),(8,[]),(9,[]),(4,[]),(0,[(1,1,3),(0,1,2)]),(1,[(0,2,3),(1,0,2)]),(10,[(1,1,3),(1,0,1)]),(0,[(1,1,3),(0,2,5)]),(11,[]),(12,[]),(13,[]),(10,[(1,0,1)]),(12,[(0,0,1)]),(0,[(0,1,3)]),(1,[(0,2,3)]),(0,[(0,1,2),(1,3,5)]),(14,[]),(12,[(0,0,2)]),(0,[(0,1,2)]),(2,[(0,0,2)]),(0,[(0,1,4),(1,3,5)]),(10,[(1,0,3)]),(15,[]),(0,[(0,3,4)]),(16,[]),(17,[]),(0,[(0,1,4)]),(4,[(0,1,2)]),(10,[(1,0,2)]),(10,[(1,1,3),(1,0,2)]),(0,[(1,1,3),(0,1,2),(1,4,6)]),(10,[(1,1,3),(1,0,2),(0,4,6)]),(10,[(1,1,3),(1,0,2),(0,5,6)]),(0,[(0,1,2),(1,3,5),(1,4,5)]),(12,[(0,0,2),(1,1,4)]),(10,[(1,0,2),(0,3,5),(1,1,6)]),(10,[(1,0,2),(0,4,5)]),(10,[]),(2,[(0,0,3)]),(4,[(1,1,2)]),(18,[(0,0,2)]),(0,[(1,3,4),(1,1,3)]),(15,[(1,2,3)]),(0,[(1,3,4),(0,1,2),(1,1,3)]),(19,[]),(0,[(1,3,4),(1,1,3),(0,2,6)]),(2,[(0,1,2),(0,0,2)]),(10,[(1,1,3),(0,0,5)]),(0,[(1,3,4)]),(0,[(0,1,2),(1,3,4)]),(20,[]),(4,[(1,0,2)]),(10,[(1,1,3),(1,1,2)]),(10,[(1,1,3),(1,1,2),(1,2,3)]),(10,[(1,1,3),(1,2,5)]),(2,[(0,2,3)]),(2,[(0,0,3),(2,2,4)]),(2,[(3,1,2)]),(2,[(0,0,2),(0,0,3)]),(21,[]),(18,[]),(10,[(0,2,3),(1,1,5)]),(12,[(1,1,3)]),(22,[(1,0,1)]),(23,[]),(22,[]),(10,[(1,1,3)]),(0,[(0,1,2),(1,4,5)]),(10,[(1,1,3),(3,0,5)]),(10,[(1,1,3),(1,2,3)]),(10,[(1,1,3),(0,4,5)]),(10,[(1,1,3),(3,0,5),(2,4,6)]),(10,[(1,1,3),(0,2,5)]),(2,[(3,1,2),(0,2,3)]),(10,[(1,1,3),(0,2,4),(1,0,6)]),(10,[(1,1,3),(0,2,4)]),(10,[(1,1,3),(0,2,4),(2,5,6)]),(10,[(1,1,3),(3,2,5)]),(4,[(1,0,1),(3,2,3)]),(0,[(0,3,4),(1,1,5)]),(0,[(0,1,2),(0,3,4)]),(0,[(0,1,2),(0,3,4),(1,5,6)]),(10,[(0,0,1),(1,2,3),(0,4,6)]),(10,[(1,1,2)]),(10,[(1,1,3),(0,2,5),(1,1,2)]),(0,[(1,3,4),(0,1,2),(1,3,6),(1,4,6)]),(0,[(0,1,2),(1,3,5),(1,3,4)]),(12,[(1,1,3),(0,0,4)]),(10,[(1,1,2),(0,4,5)]),(0,[(0,1,2),(1,3,4),(1,5,6)]),(10,[(1,1,3),(3,0,5),(0,4,5)]),(10,[(0,2,4),(1,3,5)]),(18,[(3,0,2)]),(10,[(0,2,3)]),(0,[(1,1,4)]),(10,[(1,2,3),(0,0,5)]),(10,[(1,2,3)]),(0,[(1,1,4),(0,2,5)]),(10,[(1,2,3),(0,4,5)]),(10,[(0,2,4),(1,0,5)]),(10,[(0,2,4)]),(10,[(0,2,4),(1,1,5)]),(10,[(0,2,4),(1,1,5),(0,3,6)]),(10,[(0,2,4),(1,1,5),(0,3,6),(1,3,6)]),(10,[(0,2,4),(1,1,5),(1,3,6)])]
set_option maxRecDepth 16384 in
def Zel : List ZS := ZAJ.map (ZK true Zlr)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZdR : ∀ x ∈ Zel, Zco true stop_R stop_T x := Zs ZqD (by decide +kernel)
set_option maxRecDepth 16384 in
def Zoe : List Nat := []
set_option maxRecDepth 16384 in
def Zof : List Nat := [3990016,3990272,12915922,12916572,12915662,12649682,3990290,11203534,15148242,15152338,4006016,15127388,6357120,11719488,11719505,11195217,11719168,3219584,3989632,3990304,15127104,5046400,5054592,6360096,7193088,7135360,4122784,3990144,7184896,6624466,11465678,9385170,8183936,5054657,10408512,12983296,8197330,8250578,13096796,8336594,12649984,7185920,14145372,5056000,12654428,9368526,12916316,9313280,8250318,6120658,6120398,12648960,13055186,11723264,3989888,13980882,14078464,12849664,3989697,12648576,6357184,14918144,10617024,6358226,15135694,15127374,14931804,14890194,12793042,14927708,6625116,2678912,11514830,9123026,5054976,2363520,15193948,7717376,11719233,15127105,6357504,6365312,1646720,10146368,7185936,3989648,3990288,11718849,14795264,7673042,11457024,12716544,3991056,5046784,3523072,11194945,5056016,3989664,15151296,5046848,5046464,14864896,3594784,14080544,11459104,11457089,3989633,15151297,7185921,13981532,12849728,8197980,8251228,12916306,8319950,12917760,8378204,3989906,10410496,14103762,13715292,12650332,13714642,12653778,13719388,7185938,2363904,12915200,10886144,13713920,3990162,7288018,10617344,3990017,5050945,7184577,7184961,15193940,7185618,6626304,3465728,3465344,15127040,3989889,10408513,3990081,3990273,3203201,6144512,5050944,4047360,10146369,2695296,4117057,8319169,13746688,14078529,10408448,10417102,6113116,11481280,7286976,9306688,8319168,11481281,11719232,7286977]
set_option maxRecDepth 16384 in
def Zm : List (List Nat) := [[3,10,2,4,9,12,7,18,1,11,26,13,4787,32,1048705,8],[4601,0,4541,19,6,20,70,615,29,74,1767,1581,4545,3348,52,2231],[2243,3534,2417,4304,4731,429,1685,2701,27,4786,2115,3320,1048706,2523,1499,4552],[1515,2301,1329,3334,1333,4615,5,61,3362,4599,15,3710,24,3364,3506,4311],[4600,4727,2709,192,35,1524,1475,4577,1453,3896,3415,1048703,2429,1048707,48,1338],[1513,25,1521,1720,2774,435,3127,14,443,686,1344,91,1048708,500,4525,1335],[1347,1784,3083,1343,65,1603,4364,4818,1595,2515,1789,2006,4551,3350,76,4315],[3636,54,1262,1598,1548,1048702,1048709,4524,1639,1519,3675,1661,680,67,4632,3660],[4497,1349,4574,1352,1489,44,2588,4308,4614,4763,2248,4523,30,2434,3595,4287],[1750,2602,3473,78,3111,3601,3664,1048700,2287,621,2245,1473,1092,4074,1048710,1048711],[4416,1645,2011,881,4711,4509,1366,1096,1048699,3726,1048717,494,2129,3724,198,69],[1048701,2027,49,1841,3474,2529,2537,1216,1459,3413,1799,3536,4505,1238,1098,4360],[1048712,2262,3478,3409,22,1101,3450,1048698,4260,60,1617,514,4286,3178,3346,1564],[4546,3550,4559,709,449,4288,4388,1627,3861,1316,2278,4289,1048716,3113,1048723,1048696],[4564,1540,4553,2304,2695,3365,2132,4363,1048715,4432,1878,1994,3241,1336,4578,4418],[246,2351,1361,1048693,4603,57,695,1534,3740,1467,257,2286,1048713,4575,1613,1367],[17,4853,1986,3912,21,1048704,3489,4086,263,1048689,4532]]
set_option maxHeartbeats 0 in
lemma ZvS : Zdr Zh Zoe = true := by decide +kernel
lemma capStep {D D' : List Zl} (hD : Zg Zh D) (hs : List Nat) (h : ZeE Zh Zel D Zof Zoe D' hs = true) : Zg Zh D' := ZiY Zkn Zko ZdR hD ZvS D' hs h
lemma capStepP (CP : List Nat) (hH : Zdr Zh CP = true) {D D' : List Zl} (hD : Zg Zh D) (hs : List Nat) (h : ZeE Zh Zel D Zof CP D' hs = true) : Zg Zh D' := ZiY Zkn Zko ZdR hD hH D' hs h
set_option maxRecDepth 16384 in
def Zi : List (List Nat) := [[w0,w1,w4,w2,w3,w6,w5,w7,w8,w9,w10,w12,w11,w13,w14,w16],[w15,w18,w17,w19,w23,w25,w24,w22,w21,w26,w29,w30,w32,w31,w20,w33],[w34,w27,w35,w37,w36,w38,w41,w40,w45,w44,w46,w50,w49,w48,w47,w42],[w54,w53,w56,w59,w60,w62,w66,w64,w65,w67,w70,w69,w68,w61,w72,w78],[w76,w74,w75,w77,w73,w81,w84,w83,w82,w80,w79,w85,w87,w86,w98,w96],[w95,w99,w97,w94,w92,w93,w119,w112,w117,w118,w106,w115,w104,w110,w113,w114],[w111,w116,w109,w108,w105,w91,w107,w131,w130,w133,w129,w132,w128,w148,w143,w144],[w145,w147,w142,w146,w141,w51,w140,w127,w188,w185,w182,w187,w168,w170,w184,w176],[w178,w179,w180,w186,w181,w183,w177,w171,w172,w175,w169,w167,w173,w174,w164,w165],[w166,w231,w236,w235,w225,w159,w230,w232,w227,w233,w234,w228,w219,w226,w218,w221],[w229,w223,w224,w222,w220,w212,w211,w215,w216,w217,w213,w214,0xf000c033c033c033,0x330003003300,0xffffffff54445000,0xaaaaaaaaabbbafff],[0xaaaaabbbabbbabbb,0x3330fff,0xfff03330fff,0x33330000333300,0x33333300003300,0x111055501110555,0xabbbaaaaabbbaaaa,0xabbbabbbaaaaaaaa,0x515055505150555,0x5444500054445000,0xf033f03300330033,0xffffffff54445444,0xffff033303330333,0xffffffff55444444,0xffffffff55445500,0xaaaaaaaaaabbbbbb],[0xaaaaaaaaabbbabbb,0xaaaaaabbaabbaabb,0xaabbaaff00000000,0x333333,0x3330333,0x11111100111111,0x33003300333333,0x111011101110111,0x303033303030333,0x5444544454445444,0x5544444455444444,0x5544550055445500,0x557755ff557755ff,0xfccc0000cccc0000,0xfcccccccf0000000,0xfcccf000cccc0000],[0xffffc000c000c000,0xfffff000fcccf000,0xffffc00000000000,0xffff0000f0c00000,0xfffff0c000000000,0xfffff0c0f0c0f0c0,0xf0f0f0c0f0c0f0c0,0xff33ff3300330033,0xffffcc00ff00cc00,0xffffffff003300ff,0xfeeefaaafeeefaaa,0xfffffffffcccf000,0xf0c0f0c0f000f000,0xfffffffff0c0f0c0,0xf0f0f000f000f000,0xfcfcfcccfcfcfccc],[0xfffffffff0f0f000,0xf0f0f0c0f0f0f0c0,0xffccff00cccc0000,0xffccffccffcc0000,0xffccffccffcccccc,0xffffff00cccccc00,0xffccff0000000000,0xffffffccffffffcc]]
def ZvT : List Zl := Zo Zi 256 6 (unB 49 0x60424ae58830206ad01047c908103138220c08495cb091 4)
def ZvU : List Nat := [1683,73,8324046,1804,2988,1397,2096,3961,1176,1048,3994368,2921,2929,8188032,2923,1848]
set_option maxHeartbeats 0 in
lemma Zcy : Zg Zh ZvT := capStepP ZvU (by decide +kernel) (ZeC Zh) (Zn 115 0 0 (Zb Zm 5 (unW 0x92e02c0df4b 1))) (by decide +kernel)
def Zhj : List Zl := Zo Zi 256 7 (unB 52 0xdec0818041025c30b418041025c8408189c102508408189c102500c08189d302500c0858188825c085818048825c081444041169d440818041169c082018041169c081804116ab9c081804114249c0815640411e9d3c0818041161c081964041161 15)
def Zog : List Nat := [1171,8324046,2924,3994240,15156434,1076,906,1369,1804,3961,2096,908,2921,2893,2344,12]
set_option maxHeartbeats 0 in
lemma Zoh : Zg Zh Zhj := capStepP Zog (by decide +kernel) Zcy (Zn 115 4 0 (Zb Zm 81 (unW 0x91ddf9f4df914dff05df991cdf604df410384df03afdf3afdff87dff87df0fbdf9ac4df3afdff87df0fbdf0e040f87df01f08701efa701efac4df09701ef0f87df0040f87df8701efa701efac4df09701ef09f4df9f4df0fbdf55a5ddff84df9f4df08701ef5009f4df0fbdf9f4df959660df5660dff74df57701ef9f4df55f87df63fadbdf1604df1d 18))) (by decide +kernel)
def Zhk : List Zl := Zo Zi 256 7 (unB 55 0x30212012c93247a040a2402084888144805b8109118106832b91882302065701231046180a80020820800c302814d04118604030082232003021606150946042c0c022a12800c3008581025181148b030204a302165306040946a4040c0208128d3c0818041025 15)
def Zoi : List Nat := [1171,1141,3023,2988,1369,1158,11469774,5058688,15198044,2096,2924,1688,2153,906,2937,1804]
set_option maxHeartbeats 0 in
lemma Zoj : Zg Zh Zhk := capStepP Zoi (by decide +kernel) Zcy (Zn 115 4 0 (Zb Zm 85 (unW 0x974df4bacf970df0974df70974df70343404df0f6ddf0e04cbdf2ebdf00d701ef005f2cdf1e01f74dff70df000ebdf007ddfa70df0c701ef480df040ebdf0ebdf0480df005adbdf00ebdf07a4df1e0b701ef091ddf380df324df91ddf0a380df065cdf3afdff87dff87df324df2f2ddf497df0380df4cbdf915df30ebdff25df9380df 17))) (by decide +kernel)
def Zhl : List Zl := Zo Zi 256 7 (unB 52 0xc08205818cdc0820581804cd00c0814349d7100c0820189d71074081448042d00c301500042dc30143500042dc3020b418042dc3014340411f1c096c581810d5c08214c1810d5c0820581888d5c0820180488d5c08151c04b0918144804b1b891 15)
def Zok : List Nat := [1397,2096,8188032,3023,12653056,11723329,2988,1171,3051,1816,1804,2147,3555,2921,3833,2153]
set_option maxHeartbeats 0 in
lemma Zol : Zg Zh Zhl := capStepP Zok (by decide +kernel) Zcy (Zn 115 4 0 (Zb Zm 95 (unW 0x9f4dff98df304df9f3df0fbdf553ebdf09f3df0fbdf4104df0e0407a4df6801ef0d4df0ffdf0fafdf0304df047a4df5801ef094df4801ef0d4df0ffdf0e8e8df40974df3801ef0478e8df0497df104df104df0040970df970df4970df0e07a4df77a4df0487df487df0104df408a4df0487df108a4df0104df2801ef71801ef0801ef0fbdf9f4df0fbdff701ef0fbdf0fbdf3afdfe701ef974df3ebdf5480dfe701ef974df70 21))) (by decide +kernel)
def Zhm : List Zl := Zo Zi 256 7 (unB 57 0x302051201b064818605028682202bc081448041106d2043c0e0208b1030c410601045881852083008220de43008180411f21842040c020883940a020601044185348103008220c08a5a0180411000604d00c024480030c0a050d48400186029280a420c281494180521 15)
def Zom : List Nat := [1397,7190016,2924,2986,1171,2988,2153,3896,2096,3023,6361216,3833,1804,1674,1048,2921]
set_option maxHeartbeats 0 in
lemma Zon : Zg Zh Zhm := capStepP Zom (by decide +kernel) Zcy (Zn 115 4 0 (Zb Zm 102 (unW 0x94004a801ef8e8dff98df2ebdf9801ef90fbdf99400497e8df08e8df099b0df0ab0df104dff05dfef3df0e18ebdf918ebdf3b14cbdf240df4cbdf591ddf4d4df9f3df380df304df970df080dff98df9f3df7afdf7afdf47afdf7afdf8701ef304df970df09801efa5ddf497df004cbdf2ebdf009f4df8801ef4b90f05516cdf7801ef26cdff50df07801ef0104df104df5a4ddf50590f590f7801ef26cdf4004cbdf915df4b5 21))) (by decide +kernel)
def Zhn : List Zl := Zo Zi 256 7 (unB 57 0x6a03020512012c40018102a3809620c0814491c04b106040a8e0c025883020512012c6e400102890096372000c0834195c8d0618040a6e024680033b02060123418e0102830091a0c0834195c048d00060424025926800302081606154181040b03008aa0c7008141806c5 15)
def Zoo : List Nat := [73,5058688,11461185,1073,1804,2988,8324046,3819,67,2416,2924,2089,906,3833,1951,1369]
set_option maxHeartbeats 0 in
lemma Zop : Zg Zh Zhn := capStepP Zoo (by decide +kernel) Zcy (Zn 115 4 0 (Zb Zm 92 (unW 0x7304df974dfa05df12cdf55fefdffefdf3afdf70350dfa84dfa84df350df350df799573afdf4974df3afdf4540974df7974df60cdf9998dffefdf40974dfc801ef0400497df7998df34e0febdffefdfa84df09f4df25ddf7efdf4cbdf5004cbdf54cbdf09fefdf974dfc801ef1e08701ef04021f409f4df304df0fbdfb801ef009f4df00fbdf4cbdf5725df 18))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZvV : List Zl := ((Zhj ++ Zhk) ++ (Zhl ++ (Zhm ++ Zhn)))
set_option maxRecDepth 16384 in
lemma ZP : Zg Zh ZvV := (Zc (Zc Zoh Zoj) (Zc Zol (Zc Zon Zop)))
def Zho : List Zl := Zo Zi 256 8 (unB 60 0xc08203c1804125500c081418041169d3c081418041169c0814781c04114100c081418041141dac081418041141c08141c0411424900c0814180412cd00c0814180411e9c700814180411e900c09501c041161c7009501c04116100c70081804116100c0814480410e100c0814480412c9 15)
def Zoq : List Nat := [1171,8324046,73,3961,3993984,2924,3754,15156434,906,2893,1804,908,2088,2921,3283,2421]
set_option maxHeartbeats 0 in
lemma Zor : Zg Zh Zho := capStepP Zoq (by decide +kernel) ZP (Zn 115 75 0 (Zb Zm 227 (unW 0x6c4df0cffd01ef73f0cfed01eff1f28ff1f63f43fbb593b5cdbcfe6ddf3ad01ef919fa3f19f43f0cd21fbbad01eff1f230dfa8f19ff1f3cf1f63ffafbb593c5cdbcffaf3ad01ef919facf19f503c3cbbad01ef16f3b660df28f63f526f28fdd01ef7b1fcd01efdd01efdd01ef5cd01efadd01efccf73f35c4fdd01ef5cd01ef80f19f00528ff1f5a4fbcf73f35ad01ef519f519f543f0055640001ffcdad01efcb0001ff33cdf46cdf16f2ffdf16f16f170dfb6f52cdf16f2ffdf52cdf2f7df33cdfa8fa8f5acdf16fb6f128f19d01ef9d01ef1e1544df6d0df9d01ef0e13c55540001ff1550e1bcfe6ddf1128f28f1ac0df45f0e128ff25df400e8dfc7fac01ef0480f80fe25df98d01ef009fbf0fbf73f95d01ef40f37fc4f0fbf6d01effbf028f864df91d01ef930e8dfc7fac01ef9980f86cdf80f1d01ef86cdf986cdffbf73f95d01efc4fc4f9980f19fbb0001ff09 43))) (by decide +kernel)
def Zhp : List Zl := Zo Zi 256 8 (unB 60 0xc09a01804102500c3008b8041025c08a418b8041025c083c186404102500c081974041025c083c1d2804102500c081a5804102500c3008189c102500008180534102500c30081805302500c08781c048825c2808781c04882500c30081804882500c28081804882500c0818b8048825 15)
def Zos : List Nat := [1397,8254414,3023,7190016,15156434,906,908,2356,3961,2924,2153,1674,1804,2921,1171,268]
set_option maxHeartbeats 0 in
lemma Zot : Zg Zh Zhp := capStepP Zos (by decide +kernel) ZP (Zn 115 75 0 (Zb Zm 332 (unW 0x3102b1f0af60af0af20a9fa9f0273f6bf03a504b15df60af2e01ef0a9f40440b1f5b101ef03f00b1f3b0473f0b1f003f00b1fb15df00af80f8c2c01ef006ddfb1f330160001ff6a0001ff80f7c0df75f73f6bf0903f2b44dffbf011e0273f1e01ef2045f0af715df715df0380f8ca9f075f4416f03f0b44df80f026f0010af00af229fa9fa9f00ea9f0273f0e0a9f045f0af202180f8ca9f0001f1d026f03fb1f0e0473f0acf0e003f250b15df45f0af115df0a9f1e04150df00110136bf2e076f31073f30145f0af480f8ca9f00e103011026f03fb1f0e03b040473f003f010b15df45f0af80f8ca9f715df715df046cdf16f4b16f73f16f90ffaf52cdf16f4b52cdfbcf5acdf16ffaff9f43c80f8c00e01ef072f16f830dfe6ddf311526f03fb1f0e54b54b63f55353820df03ff9f4b15eefdf45f480f8c0e0372f172f06ddf590f63fb6f0e4b5530df3bcfb6ff9f90f13c45f4be6ddf8c0e0b1f55b101ef3b101ef13b5850001ff4bbcf90f3f9f45f50b0001ff5580f8c0e0 48))) (by decide +kernel)
def Zhq : List Zl := Zo Zi 256 8 (unB 60 0xc3008a418041025c2808a41804102500c083818041025c2808381804102500c08b41804102500c303c1804102500c283c18041025c28083c18041025c4c083c18041025c09783c18041025c08383c1804102500c09bc1804102500c085818041025c0820581804102500c09f418041025 15)
def Zou : List Nat := [1397,8254414,3023,2986,7190016,3768,2096,1816,3555,2924,8188032,2153,908,2921,12,1414]
set_option maxHeartbeats 0 in
lemma Zov : Zg Zh Zhq := capStepP Zou (by decide +kernel) ZP (Zn 115 75 0 (Zb Zm 219 (unW 0x10bf0126f0bfccfb1fccf92f3b15df7c0df10192fb6f7c0df3121620b6f5673f037bf7bddf045f403c72fdbdb13101970001ff2062173f03137bf7bddf76ff9f045f40fd00e1526f26f75f0bfccf0bfb1f505560bf573f6bf500bf7301ef7bf7bddf10ac4df45f40572f172f75f52b6f252573f6bf7bf7bddf1045f403c72f75f52175f73f6bf75fdb75f523050bf2029f3029f29f073f076f76f31acdf7bf029f045f0af013125044dfb1f4620adb056073f037bf0db045f401afb1fb40001ff45fdb0001ff01044df7301ef7301ef07301ef7301ef007bddf7bddf0273f1e01ef003e01ef7bddf715df715df0345f0afa9f0 31))) (by decide +kernel)
def Zhr : List Zl := Zo Zi 256 8 (unB 64 0xc40c300818041025000df80818041025000dc408180410250c3084081804102500308408180410250000840818041025fc0c280818041025c40c280818041025000c7008180410250c28f008180410250000740818041025000c09c018041025000c0908180410250c280880180410250c304c2018041025 15)
def Zow : List Nat := [1171,8324046,13059282,2924,7190016,908,3961,898,1804,2153,1076,1414,3957,2893,3884,3555]
set_option maxHeartbeats 0 in
lemma Zox : Zg Zh Zhr := capStepP Zow (by decide +kernel) ZP (Zn 115 75 0 (Zb Zm 265 (unW 0x21103fb1f936e0df9ba0001ff011011e0200a8fa8f0e01045f0af8c030e1036f7df15e01ef55b6fb6f251031ccf145f45f21145f4e01ef8c1003f03fb1f750001ff1aa0001ff03fb1f0e0750001ff0404010e003f016a0001ff045f0af8c00110e01404500112e041e10145f0af48c01010850001ff064df95fb6f906cdf01195fb6f96e0dfa21f212375f503f03f015510367ddf18c8c01145f0af8c1095fb6f31f04a0001ff0110e01404920df01030a8f0a8f0e076f3116bf0145f0af48c0101e35e01ef5109d50001ff23376f76f0335454145f4e01ef8c532375f55031f12330335050145f0af8c595f5b6f05a0001ff136bff6f66bfb6f145df820df45f8c0 33))) (by decide +kernel)
def Zhs : List Zl := Zo Zi 256 8 (unB 63 0x3021e07011509400618040c022a12800c280818045425001810317008a84a000020601154d09400006042c0c0812800c08205818102519e010f03808204a302201e070104094604523c0e020812800c302818041025001860983008204a0030c4106010409400614820c020812ec0c300818041025 15)
def Zoy : List Nat := [1171,8324046,13984978,13985628,2421,2924,2153,1154,1072,2988,2921,1369,2982,1804,3768,3896]
set_option maxHeartbeats 0 in
lemma Zoz : Zg Zh Zhs := capStepP Zoy (by decide +kernel) ZP (Zn 115 75 0 (Zb Zm 292 (unW 0x847dfc6f052cdfc6f0a8f7c0df00bc1dfbc1df40011026fb1f0e024f04040011e011e072f172f06ddf0e024f041e0bcf010e0044dfb1f00303b021f0076f76f00bc0df044041e04150df00a8f0a8f0e076f401107bddf140144001105aa3f056044df0b1fa3f600600a0e090f00a5058c0ac0df45fdb621f037f551cf0538f044dfb1f560b40001ff590f7bddfa8c9e01ef0e8c045f45f536f058c06ddf06ddfc6f440df037fa7e01efac0df8e01efc6f52cdf07e01ef3bac0df06ddfc6f37fac0df7c0df06ddf026f72f202b1f00202f30df04bcf002045f8c037f11026f0300600bcf0040145df01e01efbc7dfbc7dfbcf037f45f8c037f11026f200b1f2e040cf00cf03b6d0df6e01ef10e028f72f172f06ddf2200220200cfbcf6a0001ff6d0df6e01ef10e028f0090001ff126fb1fa64df276f30e8df 40))) (by decide +kernel)
def Zht : List Zl := Zo Zi 256 8 (unB 65 0x20e050701980414418501028380910a20c08141c041052d500c0040a0e0208bee0020e050701045f7001028380820a2fa0c0814180410517d06040a0e0208296880030c023a010439400189811d00821ca000c0a5ce80410e5000618040c02087280031302060104394001811e8300821ca00000d0c08180425 15)
def ZoA : List Nat := [1821,8324046,13984978,7190016,2161,1816,1332,1674,2153,2988,902,2921,2924,1171,1804,2986]
set_option maxHeartbeats 0 in
lemma ZoB : Zg Zh Zht := capStepP ZoA (by decide +kernel) ZP (Zn 115 75 0 (Zb Zm 206 (unW 0x8c72f37f37f737fe6ddf72f72f2f01ef6f4df446dfa0e0dffaf0e0df72f72f73fa3f01eff25df3a2f01ef37fb6fa37f2f01ef1f01ef660df01f01ef011026fccfb1f0e080f80f204010e07301ef210b15df8c0af8c0011011e029addf0945df0f01efde01ef019addf8cbe01ef8c00100ce01ef7301ef080f80f21bf944dffe01efce01efa8f21b01df8cbe01ef8c0011026fccfb1f0e080f80f204010e07301ef210b15df8c0af8c0011011e029addf0945dfee01efde01ef019addf8cbe01ef8c00100ce01ef7301ef080f80f21bf944df3e01efce01efa8f21b01df8cbe01ef8c001101003e25df2e03e25df4040450e25df3110101ac0df45fae01ef48c0 32))) (by decide +kernel)
def Zhu : List Zl := Zo Zi 256 8 (unB 65 0x3027f0507011441813f870283808a200ac08141c041051003a040a0e020828ab020e05070104144e8107028380820a3840910141c0410513604880a0e02082883020f0511010414400181040300820a20c280820180410510604101c0c0208288302080f06010414418122028300820a20008141c06601051 15)
def ZoC : List Nat := [911,1397,7190016,12653056,1816,8324046,3819,3768,2921,2421,2924,3047,1171,2986,1414,1072]
set_option maxHeartbeats 0 in
lemma ZoD : Zg Zh Zhu := capStepP ZoC (by decide +kernel) ZP (Zn 115 75 0 (Zb Zm 106 (unW 0xfaf0fafa9f5f01ef784f01ef80f8ca9f8c6f01efac1df0faf70416fa9f5f01efdcf7bfdf7016f4f01ef80f8ca9f00faf0a9f5f01ef07bfdf76f94f01ef80f8ca9f880716f78c78c072ffaf3a64df72f677df3a64dfdb080ff9f6b6f56dcf3c7bddf3019f38f8c0072fdb8c8c538f6c8dfdbfaf0380f00a9f5f01ef7bfdf7bfdf4f01ef80f8ca9f78 18))) (by decide +kernel)
def Zhv : List Zl := Zo Zi 256 8 (unB 60 0x8141805b01041814341805b0104100c28081418d04100c30081404d041c2808141804d04100c081418048e0112408141804120100c081418048e6500c0814480412d900c08144804112d00c081444041119c08b4144404111900c082018041119c0820b41804111900c081418041119 15)
def ZoE : List Nat := [1691,1397,7721472,12653056,2988,3023,15198044,2096,906,3819,2924,1804,2153,3833,323,1431]
set_option maxHeartbeats 0 in
lemma ZoF : Zg Zh Zhv := capStepP ZoE (by decide +kernel) ZP (Zn 115 75 0 (Zb Zm 242 (unW 0x43f150df43f43f2f01efa8fa8f43f76f073f8c8c08c43fa0e0150df2afa4f944df8c8c038f38f72ff1f0f1f86cdf2af00acf0e0f1f51bfe6ddf00e6ddfe6ddf04b0df01ef86cdf526f3538f2af54b3b063f501bf5b20df5b20dfccf4b5eefdf8c480f8c0072f90f63f4b508cfaf00e75f72f1d4df5a305505acf01ef75f375f38f65fdf30e0df0e0df121df599abf01ef573ff1faf01ef500351e0af01ef795f40c7fac01ef041bf73f6bf944df8f01ef073f973f8c080f8c80f24f00dcf715df40c7f9f01ef0473f6bf601df8f01ef08f01ef73f973fc4f08c8c080f8c80fc4f01f9f5aedf16f080f16f80f073f05acdf76f3c4f5acdf8c8c05acdf15acdf8c1f9f690001ff38f173f17f01ef176f76f39e01ef08c8c519e01ef8c1f9f080f180f073f07f01ef76f76f3c4f08c8c0 38))) (by decide +kernel)
def Zhw : List Zl := Zo Zi 256 8 (unB 63 0x30c13050d0104104618040a6e020820800c3014940410410019d8103008208202b0205060104104106040a0c020820808408141804104118e010283008208201d0205060104104007040a0c020820f40814341804104118102c0830082083b0205370601041046040a800c0208208c28149418041041 15)
def ZoG : List Nat := [1171,8324046,1113,7188992,908,1158,15198044,906,1076,2924,1804,2344,2165,3819,2988,2893]
set_option maxHeartbeats 0 in
lemma ZoH : Zg Zh Zhw := capStepP ZoG (by decide +kernel) ZP (Zn 115 75 0 (Zb Zm 178 (unW 0x550001ff0b20df8c02af43fb15df3b5505506565ff01efb1fac4df8c4ef01efb1fb1f5599ddf50e43fa4f43f77fa58c8c5519f43f3b05537f43f543f43f37f43fa4f08c8c019f43f0e0543f50e43fa4f08c8c019f43f0e026f543f543f43f043fa4f08c8c019f43f0e0507c01efcd8c9a0001ff729df2f01ef43f920df43f43f00ea8f43f76fa8c8c019f43f0e075f575f2f01ef32f01ef2f01ef32f01ef0e38c8c319f2f01efa35920df2afa4f944df8c19f0226f86cdf2afa8f8c19f0a64df2af8c303fa2890001ff1bf02af145df376f8c19f025208c95f0 28))) (by decide +kernel)
def Zhx : List Zl := Zo Zi 256 8 (unB 60 0xc08144954041091c08144804b010910000c081405889100c08144805889100c08141805889100d0c0814180441c0814dc18048c4100c08141806e0410081418048db0418143418048db04100c08141806dc4100c0818048e1041c083418048e104100c30281434104100c281494181041 15)
def ZoI : List Nat := [1397,2344,8254674,1804,2988,8324046,2165,3994368,2986,1369,67,2924,3819,3051,2923,1347]
set_option maxHeartbeats 0 in
lemma ZoJ : Zg Zh Zhx := capStepP ZoI (by decide +kernel) ZP (Zn 115 75 0 (Zb Zm 255 (unW 0x75f726f790cd01ef1d4b4b73fcd01ef02f059597554b4bac01ef3e4b9902f790e4b02f4b4b9503f552e4b02f5c01ef02f97551e4bac01ef1e4b02f4b02f9c4f4b8c24f02f59755ac01ef1e4b02f0e4b02f3c4f4b4b8c1e0c6f3011ef38f43f43f543f43f3011ef30e0ad01ef03011ef8c43f5c6f38f533350dfc6f0011ef38f43f543f43f0011ef037f43f3ad01ef00011ef8c43f0e00011efdf01ef150dfdf01efdf01ef0011efa8f0df01ef76f2011ef3e062cdf00011ef0df01efaa150dfa4f040c6f0011ef38fdf01ef5df01efdf01ef0011ef0df01efaad01ef00011ef8cdf01ef0e0044df0011ef38fdf01efdf01ef0011ef0e0df01ef301011ef01f1011ef330062cdf00011ef0df01ef1e03521f400c6fc6f072f02f1f4c01efef01ef43fef01ef202ef01ef606ef01efef01ef543f73f00ef01efd50001ff50ab0001ff28c8c2e038f38f72ff1f5f1fc6f025273ff1f47f0115dfad01ef43fef01ef0 45))) (by decide +kernel)
def ZeQ : List Zl := Zo Zi 256 8 (unB 65 0x3020516064504354181028b03021acd20c0814180410d6690006040a240258488003020506012c2453018102890082122a80c081448041091d406040a24020848831302051201042441810299090082122000c08151c04109106040a248e020848ea03020506010424418102a3830082122000c081554041091 15)
def Zls : List Nat := [2165,1369,8254674,6361216,2988,15198044,1397,1804,2924,3803,2344,906,1414,2921,3884,1816]
set_option maxHeartbeats 0 in
lemma Zlt : Zg Zh ZeQ := capStepP Zls (by decide +kernel) ZP (Zn 115 75 0 (Zb Zm 155 (unW 0xb101efdbb1f06ddf12f86cdf0b101ef8ca43f7c01efb1fa8c2f01efb101ef7c01efa8c2f01ef72f3b5c01ef5063f55c01ef3b350001ff4b4b02facf50544040072f72f05c01ef7011ef55c01ef0e0a56e0ae7df37f7a8f9c4f8c8c037f7e25df9fbf08c8c07738f959ea0001ff350001ff72f7d47df7c4f0e8c06c8df0775f8c98c055cd01ef700e92fcd01ef73f9fbf95ac0df5011ef4011ef9aa0001ff7750001ff57278c8c93b0038f53a25208c8c37c0001ff0cd01ef6011ef92fcd01ef73f0fbf3ac0df5011ef4011ef1e0 26))) (by decide +kernel)
def ZeR : List Zl := Zo Zi 256 8 (unB 60 0xc30203c1804102dc28203c1804102dc0820581804102d00c0814480412e9c08203c180410d900c08144804115900c08681804115900c0868e80412e500c0814180411f1c081434180411f100c0820581810d5c0814594c1810d500c0820180410d5c082058180410d5c08154c180410d5 15)
def Zlu : List Nat := [1397,2096,8188032,15131201,8255324,2344,3023,3819,908,2986,1369,2924,1072,2338,3833,1804]
set_option maxHeartbeats 0 in
lemma Zlv : Zg Zh ZeR := capStepP Zlu (by decide +kernel) ZP (Zn 115 75 0 (Zb Zm 194 (unW 0x16c4dfae7df6bfdcf003f6bfdcf72f6c4df26bfdcff1fb6f6bfdcf0b2f0b2f0caf740c7f3d01ef041bfec01ef02fe29df06bfec01efec01ef0ec01ef02f02f0001df0fbfec01ef590001ff900c4f6d01efec01ef6c4df75f27bfdcf7bfa8fb44df48f03f140c7fac01ef041bf6bf8f01ef944df8f01ef0fbf9c4f019f7bfc4f0e01bf8f01ef944df8f01ef01c4f019f7bfc4f0e01bf8f01ef944df8f01ef01c4f019f7bfc4f07c6fa011efa011ef0ac01efa20dfa011ef007bf1bf7bf9011ef3c4fc4f0c4f1bfad01ef43f0a20df1d2af7c4fad01ef1bfad01eff1f7c01ef3b7c01ef5044df667c01ef01f7c01ef90f7bfa48f019f0f1fa01f21f0af1f044df67c01efdb7c01ef567c01efa3f7bf7c01efdb348f019f7c01ef0f1fdba2a0001ff043f03 37))) (by decide +kernel)
def ZeS : List Zl := Zo Zi 256 8 (unB 60 0x74082018042d00c4c086818042d00c0820b418042dc4c08203c18042dc0978203c18042d00c08b41418042d07408143418042d00c08150018042dc0814350018042dc08203c1864042dc08203c1d28042d074081418045c2d00c08205818102dc3014349404102dc0820381804102d 15)
def Zlw : List Nat := [1397,8188032,11461185,2421,8323265,3833,329,908,3819,906,1072,2088,1816,1804,1821,1427]
set_option maxHeartbeats 0 in
lemma Zlx : Zg Zh ZeS := capStepP Zlw (by decide +kernel) ZP (Zn 115 75 0 (Zb Zm 212 (unW 0x1729df1128f0110e01404920df0130e0310e030b2f1101b2f128fb2f0e0b2f080f1b2f00137fe011efb2f10b2fa3fb2f06b2f10cffd10b2fb2f1705df0cf6c4df1b2f10b2f37fe011efb2f1b2f00b2f00b2f180f10cfb2fb2f0729df28fa10010920df00a0920df00a2e0728fb2f100eb2f703b00b2f00e8dfac01efa20df80f0e0b2f80f70cfb2fb2f0a20dfb2fa3f006c4df0cf0b2f26c4df4416f0b6f0729df28f129dfc7fac01ef0480f80f0b410408a0001ff0407fbf00f1f28fb1fd011ef0b2fa0f1fb2ff1fb2f90f0b2fb2f0af1f00c4fb1f0b1f700b1f6d01eff1f0b2fb6f0 29))) (by decide +kernel)
def ZeT : List Zl := Zo Zi 256 8 (unB 55 0x30a0205110133461804100c02668c2808201804cd1810403170099a30c02050d015c461804100c02b88c081418049d711860982868085a313020512010b403a04340e0216f40838141c042d00e8102888085a3022d0511010b462604347402168c304c2018042d 15)
def Zly : List Nat := [1397,8188032,6361600,3023,3961,908,11723329,2161,3833,906,1804,3047,3819,2153,1171,1072]
set_option maxHeartbeats 0 in
lemma Zlz : Zg Zh ZeT := capStepP Zly (by decide +kernel) ZP (Zn 115 75 0 (Zb Zm 335 (unW 0x72f172ff1f00f1f095f95f0446df0fafc7fac01ef4be6ddf0a2cdf0730dff1ffaf311526ff9f14b503fb1f0e54b54b63f5a2cdf3820df5003f372f172ff1ff9f13c3c595f95f90f63fb6f0e4b5a2cdf3530dff1f0b6ff1ff9fb1f55b101ef3b101ef195f3b53b4ba2cdf03586cdf026f0cc01ef03f02f05b1f0cc01ef4029f3b040e0400cc01ef715df03f0011026f05cc01ef03fb1f0cc01ef0acf04040cc01ef7d4dfbc01ef715df03f0cf0cf03f0cf00cf0e8df80fc7fac01ef080f01f0480f21f0480f341e0104002f040cc01ef715df03f80f4e003f03b0a3f4029f1e040a003f0bc7dfbc7df021f7070070400e8dffbffbf0105dfac01ef0480f80f70076f76ffbf04110440e04104404480f440140e0440e0476f0f1f711e0446df095f95f00faf0f011ef07f1f0808faf76fae0140e080f0e016e076f011005aedf0e080f10cf76f110111e080f10076f11003005a0001ff03f61e04a0e003fbc7df 44))) (by decide +kernel)
def ZeU : List Zl := Zo Zi 256 8 (unB 60 0xc30149404d200c2814941804d20000c280814498a0000c081448066d00c08144818066d00c28081434192100c30081434052100d380814180521c2808143418052100c081494180521c280838141c04cd00c283c141c04cd00c0820781c04cdc280820781c04cd00d8c08144404cd 15)
def ZlA : List Nat := [1073,2152,11723264,3023,908,906,1171,6361216,3896,12653056,2096,3559,1804,3768,2924,1674]
set_option maxHeartbeats 0 in
lemma ZlB : Zg Zh ZeU := capStepP ZlA (by decide +kernel) ZP (Zn 115 75 0 (Zb Zm 290 (unW 0x1e4111efc4fc4f8c8ccafcaf3b7537fac4df75f500e8df80f580f90f590f1bf55773111ef3111efc4f8cc4fcafa3f72f6c4df4b5c7fc7f2111ef2111ef8c8c3d01ef3d01ef0e8df72f0c7f37f28f80f28f28f0c7f80f080f0c7f4be6ddf00c7f4b95975597554b4b34b0e8df7e4b0e902f54b1e02f0e4b31050e4b097550e8df4b4b30e4b502f04b02f029f72f090f00e586cdf2af003b00060df001bf86cdf526f3503f4b54b01f0e5029f2af54b1d063f501bf540e0110e05360df01bf072f090f01f4b90f63f4b505575f375f14b4b5086cdf3b554b54b00e8dfda0001ff590f590f4b830df57001bf072f716f95f95f772f172f75f172f9df95fac1df3c4b16f4c5df75acdf95f7bfdf46cdf16f4b16fac1df90f16f95f95f90ffaf52cdf16f52cdf52cdf4b52cdf7c0df1111ef0a8fa8f16f5acdf95f52cdf72f95f95f830dfb6f7c0df16f0110e003f445df00111ef16f00316f5090f5acdf7301ef7bfdf 45))) (by decide +kernel)
def ZeV : List Zl := Zo Zi 256 8 (unB 57 0x302086806010441c28102ac808240d4408196404120642040a1a4e09002102050d270481908104031382400840820189c1206e4040a0c4e0972210205062704818102890096022000c0814349d32000604100c4e99000302081606228181040b0300914000c30281434d2 15)
def ZlC : List Nat := [1431,3283,1804,2344,7190032,2924,908,1816,2893,3833,3051,2096,1076,1369,7721472,3961]
set_option maxHeartbeats 0 in
lemma ZlD : Zg Zh ZeV := capStepP ZlC (by decide +kernel) ZP (Zn 115 75 0 (Zb Zm 225 (unW 0xf1f53bf1f0f1f43f1f0044dfb1f4645f445ff1f8c08c95f6bf0ea0001ff5476f76f0044df1dc4f6111ef95f470001ffb2ff1fd8cdf63f12cdf1a8fc4fa011ef5111ef8e7df26f2af80f864df29f0c4fc4fa011ef55111ef026f5080f80f5480f29f0e0400503b5111ef26f26f5b1f160001ff55111ef026f55b1f0e0405c4f5111ef80fc7f52afa64df29f80fc4f5111efc7f5d8cdfb1fa64df29f80f7400e8dfc7f3d01ef0480f80f008c8c0080f002fe29df06bf1e002f02f0001df0fbf4c4fc4fa011ef50a0001ff080f480f86cdf0e04004b0160001ff50a0001ff0e0404b860001ff57c01ef8bf4a0001ff90ff1f37f28f28ff1ff1f044dfb1f5595fbcf044df860001ff8bf490001ff6c4dff1fb1f95ff1f95fc4fc4f860001ff5fa0001fff50dfc6fc6f029f2af00f1f067cdfc7f04b90f055e6ddfc6f0c6f05 40))) (by decide +kernel)
def ZeW : List Zl := Zo Zi 256 8 (unB 65 0x37b020806010480018604168300824000d48281418041292069c040a0c02088052210205060104a481ce01028300822000ef408141804110178040a1a0c02088000820537060104b50181028903008220000ac14941804120001060a4a0c02090000210525060104800001815d830082200000c09a0180411 15)
def ZlE : List Nat := [1821,1397,2988,8,1674,3023,5058688,1427,3884,906,2924,7721472,3833,67,2165,3051]
set_option maxHeartbeats 0 in
lemma ZlF : Zg Zh ZeW := capStepP ZlE (by decide +kernel) ZP (Zn 115 75 0 (Zb Zm 253 (unW 0x8c3bb2f72fd9cdf06ddf1064df95fccfb6fb6f94111ef770001ffecf5a0001ff16c4df0145df3111efb2f0bf0bf03fccfb1fc7fc7f8c7dfa4f6c8df28f38cb2f0bf1ccf03f03fb1f0e506c8dfa6c4df95fccf3f9f528f0eccf0bf38f5e6ddfccf73f050dcf3f9f28f33003030e030302af08111ef30dcf00332e08c8cb2f3575f375f6f7df75fe65df372f6f7dfdcf30bf6c8df399c7f38c8cb2f0575f5f1f55095fee0dfdcf9afdf8c8cb2f0575f5f1f550b1fee0dfdcfbcf8c8cb2f0575f5f1fb1f550b1fee0dfdcf0b1f011f9f175f128f01ae8dfae8df5e01ef6003f00ae8dfae8df45f6075f138f10900603f0073f100dcf01f201ef0e0104f9f4428f0460b15dfb15df600b15dfb15df45f60438f4047111ef006b15df0073f400dcf040e04 37))) (by decide +kernel)
def ZeX : List Zl := Zo Zi 256 8 (unB 64 0xe502808141c04110c29a408141c041102f80838141c04110002180814440411c40c280814440411000d3c081444041200000ced90180412000d453c0818041200c40d040818041100000da4081804110002180820180411c40c300820180411000d480820180412c40c280820180411000d3c0820180412 15)
def ZlG : List Nat := [1332,2924,3896,2088,3833,7190016,1674,1171,3047,2421,2893,908,3803,1369,2921,906]
set_option maxHeartbeats 0 in
lemma ZlH : Zg Zh ZeX := capStepP ZlG (by decide +kernel) ZP (Zn 115 75 0 (Zb Zm 192 (unW 0xad6f240dfb6f036fba0001ff5b6f0a3a0037fb111ef3e040f011ef0a08081e0faf035e0446df2e03fbf30e0fbf1e03ae01936f8cc4fcafb2f39c4fc4fa111efa111efcafcafb2f0086ddff1f03f0bf80f63f0e80f0bf2af063f09addf80fd6ff40001ff8ccafb2f550e16e0df9111ef2e14593b0eba12ff25df729df0cf5e145f110bf55d8cdf118c112a0001ff55240df8e101e3013300bf000e30430033fd0e033030fd0310bf10bfb1f93caf8cdafcafb2f00bf26f0bf103fb1fa64df229f29f76f119670001ff8cf80001ffcafb2f319 27))) (by decide +kernel)
def ZeY : List Zl := Zo Zi 256 8 (unB 65 0x49030a02050d0604400001812d8b03024000c0820a4581812000604102ca60c0900031c02050d5904a4818601028680822000d48081434041200d406040a24020880002b0205120104800010810289008240000740814480412000006180a80020900030c050d40010480005f810d0380822c40c2904141c0411 15)
def ZlI : List Nat := [1821,1397,2088,2986,1804,2988,7190032,3961,1674,3023,67,2161,1113,2924,1171,5058688]
set_option maxHeartbeats 0 in
lemma ZlJ : Zg Zh ZeY := capStepP ZlI (by decide +kernel) ZP (Zn 115 75 0 (Zb Zm 234 (unW 0x38fe6ddfa47f67ddf2af790001ffe6ddf43f190001ffb2f7115df0c6fb1f4595f73f95f3b7c01efb2f6c8df06ddf38fb1f044dfb6f37ff60001ff860001ffb2fa64df06ddfb1fb6f044df0caf2f01efd111ef90cdf065df12cdfe65df2af03f95f03fc6f31f03f944dfc6f9b1f2afe90001ffccfcafa011efcafb2fc6f99cdf26f03f03fb1fa64df2af8c7df03f53e9338f9c7fac01ef99073f9cd01ef5cafcafb2f026f537f37f0c6f540c7f00473f037f5a011ef5cafcafb2f026f500ec6f540c7f004c6f73f0c6f5c6fcd01ef470001ffcafcaf3b0729df40129dfc7f004073fa8f79c01ef7c111efc111eff80001ff0c6fc6f01bf04080f80f480f1e073f070470001ffa3fc111ef070001ffc6f4070141104410e0b02df41044b6f04464df0e4001440e0140404047e01ef1346cdf16fc6f6b0001ff115dfe6ddf9b6fb6f 41))) (by decide +kernel)
def ZeZ : List Zl := Zo Zi 256 8 (unB 60 0xc0838141c045500c283c141c0455c08383c141c045500c30082018045500c28082018045500c082018b804550000c0819cc04550083c141c04553500008144404553500008201804553500c7008141c070900c08143418070500c0838141c070106c0c30281434120000c3008205812 15)
def ZlK : List Nat := [1171,8324046,73,15131201,3768,3994368,3754,1137,906,2421,2982,2988,1804,2924,1113,3833]
set_option maxHeartbeats 0 in
lemma ZlL : Zg Zh ZeZ := capStepP ZlK (by decide +kernel) ZP (Zn 115 75 0 (Zb Zm 279 (unW 0xf1f31001211ef2e0faf00211ef008072f172ff1f04f1f0cf446df00e1c4df01c4df5c5df00bcf07c4df40011026f7e8df05503f038f024f04042e003f072f172ff1f7e8df03c3c0e0b6f24f041e0bcf0f1f7e8df03038f3b0aa0001ff0e076f76f3e003f007e8df072f2e003f01e8dfa1c0df41d4df01c0df0e01c0df1c0df03f3e095f2e01c0df0e07c4df1211ef044000cf3e01c0df0801137e8df7e01c0dfae07e8df1e014010e04150df0e0110e04017e8df0e1014472f072f0475f10f1f75f401e65df472f4e6ddf27edf484bcff9f3300303086cdf038f0302af08111eff111eff9f001bf0f1f3700b111ef2e0faf00211ef0f111ef80cafa111efa111efc4fef01efb2f8c7df2aff9ff9f03f674df2b1fb54dfe111efe111ef3af50b1f72f572ff9ff9f72f5b1f5d8cdf38f12cdf095f0b1f73f95f0b1f037f537f 40))) (by decide +kernel)
def Zfa : List Zl := Zo Zi 256 8 (unB 60 0xc08144804b100c0814481804b100c30081434048d00c08801418048d00c0814dc18048dc081434dc18048d00c08149418048d008143418048db100c083418048e1100008681c061f0d00c7008141c0455c2808a4141c0455 12)
def ZlM : List Nat := [73,3994368,8324046,11461185,2420,908,1804,1073,1171,906,3819,2083,3833,1113,3961,2089]
set_option maxHeartbeats 0 in
lemma ZlN : Zg Zh Zfa := capStepP ZlM (by decide +kernel) ZP (Zn 115 75 0 (Zb Zm 249 (unW 0x550e053b21f0524f50024f4c7f3d01ef24f0424f5054a2cdf001f46f0e04af002f02f04512f0024f05050e0c7f3d01ef050050a2cdf3e026f003b24f0563cdf3211ef54029f1e040a2cdf4e0f1f3b50e0f1f0072ff1fa3f45a2cdf4e0550524f5a4f0501f5029f29fa1d4df460df1c0df29f29f041c0dfa2cdfa3a2cdfa2cdf031c0df5460df529f29fa2cdf503524f05063cdf3211ef024f5001c4df2211ef051e0a2cdf4e0fd0150df0e0150df2e00ea330e029f3e0fd50e012f0c0001ff00400bc1df410044acdf0e40e0440e0404114044372f072f0375f16f16f10f1f75f30bc1df1677df472f416feaddf2bedfa2cdf48416f67fdf1f1f01f1f7c8df46cdf1c4df1d4dfa2cdf 34))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZvW : List Zl := ((((Zho ++ Zhp) ++ (Zhq ++ (Zhr ++ Zhs))) ++ ((Zht ++ Zhu) ++ (Zhv ++ (Zhw ++ Zhx)))) ++ (((ZeQ ++ ZeR) ++ (ZeS ++ (ZeT ++ ZeU))) ++ ((ZeV ++ (ZeW ++ ZeX)) ++ (ZeY ++ (ZeZ ++ Zfa)))))
set_option maxRecDepth 16384 in
lemma Zy : Zg Zh ZvW := (Zc (Zc (Zc (Zc Zor Zot) (Zc Zov (Zc Zox Zoz))) (Zc (Zc ZoB ZoD) (Zc ZoF (Zc ZoH ZoJ)))) (Zc (Zc (Zc Zlt Zlv) (Zc Zlx (Zc Zlz ZlB))) (Zc (Zc ZlD (Zc ZlF ZlH)) (Zc ZlJ (Zc ZlL ZlN)))))
def Zhy : List Zl := Zo Zi 256 9 (unB 68 0xc2808141c048825000000c0818048825c08203c141c04125500c0838141c0413190000c08141c04114100dac08141c04114100c7008141c0411610000c08681c0410e100c0838141c0410e10000c0814440410e10000c0820180410e100c081434180410e100c081418045c10e100c0814341804131500c0838141c041311 15)
def ZoK : List Nat := [2088,3283,2986,8188032,1951,1674,2924,2421,3833,2893,902,1816,908,7721472,6364192,2921]
set_option maxHeartbeats 0 in
lemma ZoL : Zg Zh Zhy := capStepP ZoK (by decide +kernel) Zy (Zn 115 312 0 (Zb Zm 583 (unW 0x31d4edf88f13b1d90f40c34b87f01f3c4bfc0e4ba2ffcf4b4b3d330df3e6f97f83f83ffc3d93d90f15af5af3c4bc0fc0f4b1e031314c1d01f34b1d4babf4b33d3e6fc1f3c1f83f3c1f33d31b0f2b17b1dfc3f4b4b2b2b4b1dfc1f2b13d044012fa2f2d7121efcc11ef3d5af97fa70074f2e0fc06121ef05b3d41f85121ef5121ef022f83f83ff4ff4ffc3da3d2d1e05bd4edf9797fd01ef3c0c79987f9791dcd9fc9cdbb7993cf3f9f5fdf0e9cd9e6f7922f3c83f9983f99fc93970e93c57f9cd778cd997d4edf0ecd73c1dfd01ef0c9cd87fb3ffcbb79f3ff5fdfcdcd9e6f22f83f83ffc997cd0e1d4edf3c4c4c588f13b3b1fd01ef0c5270df87f570df1270df14c54cf3ff3ffd01eff5fdf0e1e6f97f83f83ff3fcd0e15af5af11c0fc0f11491df410411b0f0440e041044044ac44001440022f014040404140044001c0404031009bf2e0fc0cf11ef0708086b22f0e0fc708081c1cfc2e0b0f1e087f2e0330e0ac1e031e022f6e031e01c001c3e033a1f3b0f01304c00330430033fd0022f033030fd00e300a1f33001c03030a1fb0f330030309d4c04cf0f03023f04121ef3022f0033078f1e03a1f1c1e09d1cf0f04ca1fb0fb0f4c4cdc9dfd0f7b11ef04acac341040470df040904c22f0007f007f1e094ca1f1c1c07f0e0a1fb0f33551e39d4c54cf0f53523f53121ef22f83f1e378f83f0e3a1f0e33b03b8f3c021ef7c021ef97b8f2121ef3ab8f3aafcfc48f7fcf7c021efa322f83f83ffca1121efa7a1fa7291df0a 69))) (by decide +kernel)
def Zhz : List Zl := Zo Zi 256 9 (unB 68 0xc0819540410250000c0818b804102500c082018b8041025c083c141c6404102500c081444640410250000c08186404102500c0820186404102500c0814186404102500c08141d740410250000c081d2804102500c08201d280410250000c0819cc04102500c08141e580410250000c08180454102500008141c05341025 15)
def ZoM : List Nat := [1397,8254674,2096,3994240,15156434,906,3023,1804,3961,3047,908,3819,1072,2924,1816,902]
set_option maxHeartbeats 0 in
lemma ZoN : Zg Zh Zhz := capStepP ZoM (by decide +kernel) Zy (Zn 115 312 0 (Zb Zm 658 (unW 0x11d45df32d11ef30040f990001ff40f06000f31092f60f0ff0f490df62003009d11ef00103003e2f300f1b0f017b1dfc3fea11ef6461df61632f022f22f10300c56020f750001ff6048f348f660adb0562c05a0001ff6390df6200a1e0fd0300dbe2fa5b0f057b1dfc3fdb6361df6650001ff632f022f22fca0001ff050c5750001ff0520f5648f348f62c5a0001ff6090001ff20280df590ffd3a6d11efc3fc3f5940001ff650991df0500f421db4f0901f241f2bf5afc0f000e2010e061e032f220041f2bfb121ef235af2c0fc0f20332f1e0130e03011fd001f0fd060232f1e2010df22fd03041f0e02bfb121efc121ef2e2f31b0f017b1dfc3fea11ef2603332f222f22ffd033103b31fd5110c1f195622010df141f0c1f132bfb121ef236d11efc3fc3f2630fd0131e010010061e032f0e20041f002bfb121ef235af2c3fc3f20332f0e034f3b0e0134f034f020034f02ec11ef2095af34fc0fc0f40e0332f8800160e06034f0e0604ba2f4b04b4b3bf609b34f09b09b041f3e02bfb121efa2f9be2f11b0f01bbfbbf4b6034f632f0889b09b1103b0e6046a2f4b629b41f04b4b9b2bfb121efa2f16d11efc0fc0f4b409b09b0160e0300d10d660a80df01e22cf232f232f0e26232f2011e0603032f0e2a11001a121ef2ea11ef2891df02b0140f34f001d0e0134f034f0e200f0f32f32f039f32f34f0e32f020e032fa5af5af034fc0fc0f5202132f1e0130e0340485f030acf0e1fd010203060231013fd010fd010fd01341adf322f16af022f18f1df4ea11ef407f032f04b1df9121ef1334f2e0590001ff1150df0049b34f03001103013041f3e0f4f39b035af0134f4c0fc0f13032f00e1889b03 78))) (by decide +kernel)
def ZhA : List Zl := Zo Zi 256 9 (unB 60 0xd04081804102500c088018041025c30082018041025c28082018041025c4c08201804102500c08a41804102500c083c18041025c30081418041025c28081418041025c4c08141804102500c08c81804102500c08601804102500c08f418041025c0820f418041025c0814f418041025 15)
def ZoO : List Nat := [1397,8254674,3768,7190016,2165,15198044,3023,908,2924,906,1414,3884,1076,2153,3833,3819]
set_option maxHeartbeats 0 in
lemma ZoP : Zg Zh ZhA := capStepP ZoO (by decide +kernel) Zy (Zn 115 312 0 (Zb Zm 718 (unW 0x30110115020603b00eb460240b0df045001fd03002d1e04871df1e1806df4ea11ef4cbf032f06af6af2b0141f41f3cf3d121ef33114c55daf16130d1d6f4c5860001ff121531f313113eb0df0e1331313131e1771df2e17b1dfc3fea11ef1ac7b32f0e1331154c5b3f1012520c8f555c20f56525263f55153c90001ff0480df5820df5ca50001ff215c3fc3f47b7b0b91df0530d10d3c3b1013b21f3c03b590001ff3c52c2c663fa2f0e25fd30380df3c530df950001ff613cc3fc3f27b7b0a91df03c31e13110112ffd10770001ff563bfd21e26dfbd11efec11ef0c1f13f4f311c3fc3f47b7b0fd01311eb0e1eb31190001ff070001ff2161eb3112f92feb121050df92f331311331310e31e10e37b1dfc3fea11ef1ac7b32f122f22f113eb1100f300feb11513b552565eb13bd6f558fa3f255db113b2d1fd1cf3151070001ff0e15112b57b1dfc3fdb5ac7b0e2b1101104c5010020206005c20f0e020205a2f32f05012e05ca2104c3fc3f4ac7b32f1e00d10d3c010062e02c2c00fc1e2a2f32f22e0cd0102c3fc3f2cbf7b32f1e011013010065e021a2f32f00e26dfbd11efec11ef00f4f3014c3fc3f4ac7b32f1e011eb0602d11ef30e0206000f31092feb6206003001031e00e300f1016167b1dfc3fea11ef6ac7b32f022f22f1030168edf36801ef660606002060a1051af620600100fd031e00e1012b67b1dfc3fdb6ac7b32f02b01013011fd0e90001ff039d11ef002c03404fd024e8ddf5003009d11ef003310120338f1dfc3fea11ef4ac7b32f0fd033105315511022512c52e8ddf0c1f10e3c3fc3f23c3fc3f47b7b0fd0131e010010022002c1a2f32f00278f0e034c3fc3f23c3fc3f4ac7b32f0e0 78))) (by decide +kernel)
def ZhB : List Zl := Zo Zi 256 9 (unB 68 0xc2808781c04102500c0820781c041025c280820781c04102500d8c08144404102500c2808144404102500c4c08144404102500c08162044041025000980c0818041025000fc0c08180410250006c0c0818041025000a80c0818041025000c40c08180410250000c3008180410250000c2808180410250000c4c0818041025 15)
def ZoQ : List Nat := [1821,8324046,13984978,7190016,902,1072,3961,3819,2988,2924,1171,1414,2153,2161,906,3768]
set_option maxHeartbeats 0 in
lemma ZoR : Zg Zh ZhB := capStepP ZoQ (by decide +kernel) Zy (Zn 115 312 0 (Zb Zm 628 (unW 0xd1d0d88f34f02c2c02c2c0db0434f0097f03c034fbbfbbf47b0aea0001ff0db88f20e602c2c6fc0e39f239f03b3c90f97f39f1221ef4c0fc0fdb7b7b0dc11efdc11ef3c0d06db2c02cdba2f580dfc0f7bdc11ef011015fdf88f02024c04c5c136df00221ef040df0e02024c05010029fdf97f5ca2104c0fc0f47b1e00d10d88f061e02c2c04e20e097fc71df0102c0fc0f27b1e0110188f97f97f2e029fdfc1f0e0200e26dfbd11efec11ef97f3014c0fc0f37b0e088f00100c00c022002cfd1e0278f97f247df635dfcd11ef041f34c0fc0f23c0fc0f37b0e00e30603040f003042f42f20e304303041f41f300302d1e033010e3017b1dfc3fea11ef47b0eb00e3d6f0e3d45df32d11ef34c52c6332330d336f9d4ddf367e3d4ddf0e32311e3517d9dfc3f1d11ef97b6eb1e34c4c370001ff2e35c5c63300f34c3ba4cf2f121ef2e28e34aedf223311e3eb17b1dfc3fea11ef2dc9df7b2cf2eb0e3010033060349f04c003042f42f23349f30430b16df3e121ef3fd0e030fd03301349f33017b1dfc3fea11ef47b0100e3133132361e34c46fa3321e37a0df9391e349f5e33d1dfd4f13871df117d9df9ea11ef1a113e2f33001f101fc90001ff40f04c555c020f060001ff606a0001ff4040df02650001ff24ca0001ff04c4f40df500820dffd0c1f550001ff3012f04c005c00457f520158bf04c5806dfc3fea11ef47b0790001ff05300d10d12f0970001ff8bf0040df02c2c601af003e2e30df220530dffd032e022770001ff3c6013c8bf03c7b1dfc3fea11ef27b2790001ff03c30270001ff1fd101130fd060fb0001ff0034fd02404720df0fd03e26dfbd11efec11ef1e0331fd011017b1dfc3fea11ef47b0fd03 79))) (by decide +kernel)
def ZhC : List Zl := Zo Zi 256 9 (unB 68 0xc7008141c041025c28f008141c0410250007408141c04102500c0908141c041025c280880141c041025c2808a4141c04102500c0838141c041025c280838141c04102500c08b4141c04102500c283c141c041025c28083c141c041025c4c083c141c041025c09783c141c041025c08383c141c0410250000c08781c041025 15)
def ZoS : List Nat := [1171,8324046,15198044,7190016,3047,1072,906,3768,1674,2924,2421,902,908,3321,2921,3559]
set_option maxHeartbeats 0 in
lemma ZoT : Zg Zh ZhC := capStepP ZoS (by decide +kernel) Zy (Zn 115 312 0 (Zb Zm 411 (unW 0x20d10d24c4c300f134f34f034f00f206a0df131f368df10d4c54c2cf34f2221ef103d8fcd117b7b01134fc0fc0f1f3f7b2cf0a1df410190001ff5a0dffcfc31f0cd081dfc0fcbf0011034f0031e01d1920df014049b32f34f0309b03041f041f0041f00d8f0f4f30e10134f4c0fc0f130ac7b32f0889b0334c2300f4c34f4c55d11ef5d11ef1000f4c320d60001ff530d31f4c122cf34f334c03d8f0e354c050134fc0fc0f3ac7b2cfb40df350d490001ff5d11ef1a0dffc5fc0cdf71dfc0fcbf0101690001ffe90df92ffc9c0fcbff91df31214266020d90df66fc5fcf6603d8fa04c0fc0fdb7b7b0e91df03c0ddb603bdbc0f7b01310169edf46901ef202d201d1a20df9b2fcf49be26dfbd11ef2d0313648df247dfd8ff4f104c0fc0f1ac7b09b09b0d10d1dbdb2d990df3cdbfc252fcf452dd8f47f104c0fc0fdbd0f7b0d91df03c0ddb423b52c0f7b01443bb1adfbd11efc0fac02d443b2dbd11efc0fac0db3cdbdb590df5c0f7bc91df04af6034f0061e060afc4039f4639f34f039f600a0041f1e039f04e2fa3c03c34f6bbfbbfdb60ac7b32f022f22fac0001ff090f 52))) (by decide +kernel)
def ZhD : List Zl := Zo Zi 256 9 (unB 72 0xc0838141c0410517d00000c08141c041279000c0a24141c041279000c4c08681c0410e5000c4c08141c0410e50000000c08e80410e50000000c08180410e50000000c081c0674e500000c08141c04131d00000d0c08141c0425000c2808141c0454250000000c0818045425000008141c04553425000c2904141c041025c40c2808141c041025 15)
def ZoU : List Nat := [1397,8254674,1816,2161,15156434,10421198,1674,3023,3051,908,8,2924,1072,3819,67,1688]
set_option maxHeartbeats 0 in
lemma ZoV : Zg Zh ZhD := capStepP ZoU (by decide +kernel) Zy (Zn 115 312 0 (Zb Zm 606 (unW 0x72cb3f2c7bae2f2ca076074f006087f0e060a40749b03bf609b09b041f3e0f4f9b3a7b713f07b705f67b0c0fc0fd20df67b07b32f089b07b9ba70774f9b087f0e606769b41f015f15f9bf4fa7b13f7b05f7bc0fc0fd20df0e7b09b09b7b4114134f474134f29d9d402bdf21f104234f4636dfdd11efad11ef714f4f17b1c1c47b7b11c0e7b47b7b05f4047b0110134f070034f29d9d002bdfc5f0e0234f0638dfbd11efad11ef0f4f37b1c1c07b7b11c1e7b47b7b05f8807beb1eb14c3bbb3e2113b13b122e2f11b0f2b17b27b2222f22f2b11eb1eb14c3bbb3e2113b13b122e2f11b0f2b17b27b2222f22f2b11914b4b4c5e4b11711e4be2f11b0f2b1bbfbbf0e4b7d4b4b950df1033074f003087f0e060330f0f430f0f30034e00e37b313f07b705f67b0c0fc0f337b07b32f088eb07b309b9b010037d007d07221ef003b16df0e087f0e03b1450df03409b049b7221ef030337b1889b07b9b5af07b105f7221ef4c0fc0f137b07b6221ef000d10d7d01d003221ef0c02c2c087f01f0024f043221ef5221ef0e07d940df3c0e01011e04b1df03221ef4040eb5df00b11efeb1eb14c1d01feb11d24f85f24f19b0df1fd1fd1fd14d9df14b1df14c5df2b4b1df18b1df24f4221ef2b891df0b11ef2b3221ef0087f0e01cf1150df0049b3221ef040041f007d1e0f4f9b0117d0401400114b1df43221ef4220df4140e00b11ef01e10d10d2207d0034f0cfdadf2c87f0b0df0020234f3bf2d7d181df1e5af1b0f5af34f4045afcbf032f0e05af0117da2c7a0df93ca1181dfe2f9f3f940df 72))) (by decide +kernel)
def ZhE : List Zl := Zo Zi 256 9 (unB 68 0xc082038141c04105100c0910141c041051c083910141c041051c08203c141c04105100c08f8141c041051c0838f8141c04105100c0994141c041051c083994141c0410510000c08141804105100c0838141804105100c08141c64041051c0838141c6404105100c08141c06281051c0838141c0628105100c08141c0410517d 15)
def ZoW : List Nat := [2096,8254674,1397,1816,3994240,15156434,2153,3819,2921,3023,2924,902,2986,1688,1072,1414]
set_option maxHeartbeats 0 in
lemma ZoX : Zg Zh ZhE := capStepP ZoW (by decide +kernel) Zy (Zn 115 312 0 (Zb Zm 270 (unW 0x661d15f0d070d74f88f88fdb040c8f970001ff7643bf36f700e713f37ac0f32f7d6f88f46fa3c00f3cdb12f57f5713f070022fa221ef06008f2df0e08221ef8221ef497f3bf9221ef313f090f97fc0f32f80db97f68221ef070074f4e08221ef8221ef43bf0bd11eff4f70e13f07c0f32f880078221ef713f00bb6a1f074f0060600adb0bbdb1af606600a0e0a1f1e0db3a4af13f03c66005f6032f0e090fac5f0bba1f74f1dacf60660bb21f6090fa1fa13f605f0074f0070e0a1f0a1f0032f03bf041f448dfb121ef0313fc0f0732f88006a1f15f448df074f003bf03b75e04a1e0a73e007f032f15f015f36f70015f00f00f74f00f57f48f73bf71d74d0001ff13fc0f32f7073c0402cfa2cf07 34))) (by decide +kernel)
def ZhF : List Zl := Zo Zi 256 9 (unB 73 0x3130205070104144001813a028380820a2000c0820141c041051061404100a0e020828a603020e050701041470818107028380820a2bc0c0838141c041051ea06041c0a0e0208289b03020e050701041455018107028380820a3800c0838141c041051063e041c0a0e020828830a020e050701041441898107028380820a20c09d038141c041051 15)
def ZoY : List Nat := [1171,15198044,2153,8324046,3819,3993984,1072,2924,902,2421,906,1688,2921,1414,3833,1821]
set_option maxHeartbeats 0 in
lemma ZoZ : Zg Zh ZhF := capStepP ZoY (by decide +kernel) Zy (Zn 115 312 0 (Zb Zm 178 (unW 0x36f7070074f1e0704032f3bf0e26dfbd11efb221ef313f13f0713f05f32f8800702d02d74f0a1fa1f0061e032f3bf041fa13f705f32f880a70788f40e603b665a2ffcf66015f3c797f313f005f05f4000d06db6036fdba2f670001ff13f05f07741f13fbb3ba1f615faadb0d7bf88f68221ef05f0da778221ef13fabba61afa1f5c368dfa0749fb16df0049f7aecf73b0db3cd7f474f674fdbbba2f15f05f13f05f0ddbdb13f3e0001ff077e26df713f02da1f615f0 23))) (by decide +kernel)
def ZhG : List Zl := Zo Zi 256 9 (unB 68 0xc0838141c04112d00c0814341804112d00c081418045c112d0000c08141c04111900c0820141c041119c0820b4141c0411190980c08141c0410511840c08141c0410510bc0c08141c0410511d40c08141c04105106c0c08141c0410510a80c08141c0410511800c08141c04105100c7c08141c04105100c2808141c041051 15)
def Zpa : List Nat := [1691,7190016,2356,2921,3803,12653056,1688,906,2924,3819,3047,1332,13059282,2893,1414,2153]
set_option maxHeartbeats 0 in
lemma Zpb : Zg Zh ZhG := capStepP Zpa (by decide +kernel) Zy (Zn 115 312 0 (Zb Zm 513 (unW 0x310022f1321ef005c0e03601ef06121ef086b3f1df5e11ef0d8fa0807b7b07b7b083f1c022f6af31001050e7f4c04cf0f42f00e42f5023f04121ef3f1df5e11ef000321ef0321ef078f042f307b7b007b7b07b7b042f83f1c04c22f6af6af4c5c5c4cdc9dfacd0f6e11ef042f42f4ac42fac341040b3f040b4f3f1df5e11ef007fac0094c07b7b0ac7bac07f1c1c0083f1c000e10e0405c0e0c5f0740ac49b01b2df409b09b070083f0247df0e0f4f9b37101407b407b007b9b09b0e1077d45c41d1001f1a20dff0f42fa2ffcf442f9b10719b83f83f7d247dfd8ff4f307d7b42f7b42f7b9b7d1d3af42fa2f717d42f7b3cf7d121ef1e05c0070403bf041f41f083f073c0f7b00bba7b8fa000f46a0b8f5ca48f72221ef015fa7a83f733ac0f7ba077bff221efe221ef3e11ef0e605c6a32f32f453bf083f83f7a83f83fe2f43b3c0f7b007d121ef60e221ef6048f5c6a32f32f448f73bf041f41f7783f4733ac0f7b00bba7b8fa000f45c5c0b8f5ca368df7f121ef73601ef2221ef0f4ff4f7a83f3601ef7b7b0733ac0f7b41e049f005c00403bfb16df7e121ef1e088073c0f7b870747d7d0403d5ca04a73bf0783f1d7e60001ff979a3a7a30490001ff70538df3e11efd221ef06005c5c0c221ef00db04bb0443bf015f00538dfa221ef83fa02d0001ff034fc0f7b0071e05c0db043bf0083f970c0f7b0 64))) (by decide +kernel)
def ZhH : List Zl := Zo Zi 256 9 (unB 68 0xc0814dc18041041c081434dc1804104100c0814941804104100c0814f41804104100c08141864041041c081434186404104100c081418048c1041c08143418048c10410000c08141804d04100c0814341804d04100c0814180410420100c081418041042650000c0814c004132500c0814341804132100c0838141c04127d 15)
def Zpc : List Nat := [2161,1397,8254674,12653056,3023,3994112,2988,1674,3051,2153,906,2924,3884,1072,2923,908]
set_option maxHeartbeats 0 in
lemma Zpd : Zg Zh ZhH := capStepP Zpc (by decide +kernel) Zy (Zn 115 312 0 (Zb Zm 514 (unW 0x550522a4f05daf20de0df4d050df4d624d92f034d3513f7b7b1e392f4d6a1dfa201df5050df2a4f7b35a1df5500f300f5225057f552520f80001ff0be0df5065620db2d03047f13f57b7b513f13f0504a1df050a0e020ed4d54d02024ded04d313f7b7b023ed4d0e0ed0a2e06002cf4d4d2fcffcf24d04ded041f2bfb121ef2313f7b7b2ed034d0e02066010df61f2bf7b0ed4d85f4d4ded03ba0e02300204d04d2061f3e04d04d61f3a3e02c0ed07f04d61f0585f1d330061f0040535390f55390f01f5534b1d1d4babf590f4b590f4b4b33e6f61f361f535361f61f0e3513f554b7b7b334b4b90f90f10f61f85f61f3a4f55abf5e54be6f561f313f7b7b34b585f61f50e00fed0d4d54d4deda4f4d01f3513f7b7b3ed4d460001ffa50552ed5ed2cfa2cfe90001ff0530ced4d54d4dede6f4d47f13f13f57b7b5ed4d560001ff053552ed5ed4d04def0df0530460e0604321ef00807df06044207df0446207df064d4321ef0043e0207df04a4413f046807df7b807df04321ef64d0ab04043a00fd050e05004121ef05121ef5121ef0032d13f2d7b0e085f000c710c00c06901ef7d7d005c5c87f02c2c0bbf03601ef0efc0c0fcfc7d6121ef0fcfc5c5b648df648df0c2321ef0c648df648df83321ef3321ef0648df2321eff4f0e648dfd8ff4ff4ffc7bc11ef0c013f13f81c1c0fc13ffc5b 63))) (by decide +kernel)
def Zfb : List Zl := Zo Zi 256 9 (unB 73 0x31f0205060104104001a70102830082082000c30081418041041000614040a0c0208208003130205060104104001ce0102830082082000c088014180410410006047c0a0c02082080030205a00601041053018102868300820826c0c081434180410415406040a1a0c020820c90302050d0601041041850102868300820820c4c08143418041041 15)
def ZlO : List Nat := [1951,8324046,12653056,7188992,908,1076,906,1674,2924,2417,2153,3051,1804,1427,3819,2988]
set_option maxHeartbeats 0 in
lemma ZlP : Zg Zh Zfb := capStepP ZlO (by decide +kernel) Zy (Zn 115 312 0 (Zb Zm 413 (unW 0x3ba4f05d221efed02024d54d23f4ded061f006af4da27b7b507b7b05c05fed4d1e0600001ffa4f0020ced4d54d23f4ded061f004dbf0001ff507b7b05c05fed4d1e01da4f040f020ed060e02024d4d054d54d4ded061f0e0ed04da2507b7b05c05fed4d1e00da4f0d000c0600eded02cf4d0e2fcffcf24d04d4ded004d2cd0507b7b25c05fed4d1e0500001ffa0a1e0eded04d4d024d720df4d23f4ded0e26dfbd11efb221ef4df4f3057b7b05c05fed4d1e055260e0eded20eded04d4d024d4d054d23f4ded002d4d6f0001ff50e05c50fed4d0e0300c12f55000eed500d4d2cf2cff60001ff254d23f4deda4fa810001ff5034d0b355440001ff0e57b7b35c05fed4d7a1df050a00c00c22f6afed4d020254d23f4ded3f1df5321ef9221ef648df4d327b7b37b7b05c05fed4d1e0a02d02d02ed4d54d23f4ded4d37b7b032c05fed4d1e03b340f23f41f37b05f0361d264cf23ff4f337b05fa0a4f49f323fb16df30049f7b05f06a4f3323f3539aa0d06b3f2663f252770001ff7b05f021f0370001ff720df9f0df023fe26df61f7b05f0 51))) (by decide +kernel)
def Zfc : List Zl := Zo Zi 256 9 (unB 66 0xc081448041091000302050601042440c08144818041091000302050601231040c08143418048c41030a02050d06041040c08143418641041030c02050d0104104980c0814180410412f0302050601041062c0c0814180410413f0302050601041046c0c0814180410412a030205060104105240c081418041041 15)
def ZlQ : List Nat := [1427,2153,3884,8324046,908,7188992,15156434,2924,1072,2165,906,1048,3051,1414,2151,3961]
set_option maxHeartbeats 0 in
lemma ZlR : Zg Zh Zfc := capStepP ZlQ (by decide +kernel) Zy (Zn 115 312 0 (Zb Zm 546 (unW 0x12f4c553b557af53bd6fed57af57af7af3e2d0f7b11ef3e27af2ed21d02f1cf5502f7af53b501df02f02f228f0001ff011df0e527b7b1e21d0001ff5c0001fff6fa3f504c550e07af5a3f0ed07af022ac11ef2e27af2ed2002f1e07af002f02234af50527b7b227b7af0e210f01cf054c51d051e2512f55d0f7b11ef3e20c10001ff502f502ff30001ff7b7b27b7b29a1df050550e050de11ef00a63f0585f505de11ef0021fa0e0890001ff1e061faa1d500160001ff524f5220df024f024fde11ef500521f0585f5505f0f05023f063f21f1d61f561f0a505524f0524f550e0f0f0dd4edf0538df4d60601f05523f003af0e0e6f8e0df50f81df007b7b205f05f20e04d0010df0f0f0066060e02bf2bf61f61f02bf38321ef8321ef27321ef7321ef21e054c26ed3bed252edc5f55eded50f0f23f521d063f505290001ffed7e0df5b20df0260001ff257b7b408a1df0530a1fa1f0e0ed02d4edf3ed041f41f00537b7b005fed1e053b9dff221efe221ef56801efed34d4d20d3ed033e2f27b7b50e37b7b305feda0501af353200f00fed0d3ed061f0e350e37b7b305feda3505322d11ef555df32d11efed34d4d20d3ed033e7f05f05f250e37b7b305feda0504c4c53000f363000fed4cf2f121eff0f2f0fed0f4ff4f33f0f050e37b7b205feda3a1e049f0049fed0249f3edb16df36321ef4e0549f349f7b7b005fed1e05526303203ed0233ed0349f4e0df35c61df47f90e39edaa3a3 68))) (by decide +kernel)
def Zfd : List Zl := Zo Zi 256 9 (unB 68 0xc08203c141c0410d90000c0814440410d900c082014440410d90000c0820180410d900c082014180410d900c081434180410d90000c08201804115900c0820141804115900c0814341804115900c081418045c11590000c08144404128500c082014440412850000c0814581810d50000c0814180410d500c081458180410d5 15)
def ZlS : List Nat := [1397,8254414,2096,3994112,8324046,3819,3051,1048,3833,2153,2924,1072,1804,1171,908,1816]
set_option maxHeartbeats 0 in
lemma ZlT : Zg Zh Zfd := capStepP ZlS (by decide +kernel) Zy (Zn 115 312 0 (Zb Zm 608 (unW 0x427d0acf239f5121ef2bf7b13f7d7e07d1e207f2207f27d207f20225b5e02de1df5121ef2230013f0e07b1e0250f5b2310088f7d07d7d2e239f6121efb321ef05b05121ef5121ef097f7d2bf5121ef2313f07b7b007d7b7d050f5b013101d30e03e2010df225b030e05121ef30022bf5121ef223305f11ef0037b0e03250f5b2310030e0224aedf6121ef205b05121ef5121ef0e02bf5121ef2313f07b7b007b7b0050f5b31001e29d03202010df02223f24121ef5b05121ef5121ef09d02bf5121ef2313f7b1e050f5b013105310b9f00340452c0030e0d321ef30e25df5e11ef3000e301c003c3f030a2f401c60310031e0b9fa2fcf11ef02c0d321efd321ef005e11ef5e11ef0635df5e11ef031c0c3fc3f007b7b00fc1c03100c1f050e0f0f05023f04121ef5e11ef0c321efc321ef0635df5e11ef0031c7b1e01c00b9fdc9dfd0f7b11ef040eac2c3401f04036f040b4f5e11ef635df5e11ef007f0091c7b0ac1c1c001c7e0b9f007d0e034007d0ac002c3e0247df00635df5e11ef1e03001c0e07b0e0ac001c00310088f7d07d0b9f7dfd00a2fcf11efb321ef2c0a321efa321ef097f247df247df7d635df5e11ef031c0c0fc0f007d7b7d0fc1c000cbb60e02cfa4d01f4d0bbbbfcffcf36f64d069d020f9321ef600662c2c4d00a1e04d090f90f09d0aac5f13f0bb67b7b602c60e090f00cbb60e069d020f9321ef6002cfa4ddb4d0bbdbfcffcfb3f64d0662c4d2c00a2e09d04d090fdb3a57f13f0bb67b7b602c604d0e090f0caa3f0bb3b61d09d20f9321ef662c2c0ad6f0bb21f6911df062c02c090f9d090fa13f7b7b62c00 75))) (by decide +kernel)
def Zfe : List Zl := Zo Zi 256 9 (unB 68 0xc0820601804102d00c0814481804102d00c0814581804102d00c0814941804102dc081434941804102d00c082018b804102d00c083c141c0411d90000c0814440411d90000c0820180411d90000c08681c04133100c0838141c04132d00c081434180413290000c0814341810d900c0838141c0410d900c083c141c0410d9 15)
def ZlU : List Nat := [1397,2421,8188032,11461185,11723329,2153,3833,3023,1674,908,1816,1072,8,902,2407,1171]
set_option maxHeartbeats 0 in
lemma ZlV : Zg Zh Zfe := capStepP ZlU (by decide +kernel) Zy (Zn 115 312 0 (Zb Zm 519 (unW 0xcd7f9bf0c68edf36801ef00200c21f2100c1fd2e010c0e01c50f4cb0fb0f4c314c04c01e2904c04c0d0f7b11ef3e202f04c00302f0002f00202f4c1c2e01c1c050fb0f312022d6f09d20faf11ef020a700b3f0c5f0e0a3e09d09d1e0a1c1e09d1c050f50f07b0fb0f000f300f122709d20faf11ef02720d0f7b11ef0250df0e02702d2e09d09d072d1c009d1c50fd7f0250df00f201f200709d0050fb0f20faf11ef048f348f0b3f0720001ff2a090f0fd1e0a01c0050f100f300f1a0f0421ef044002d3e0102d8081e047f10e081c1c50f1e06af1e087f2e0340e007f1e01ae046f33e01c001c0050f0e01322f16af01304c00340485f0013fd0e0c1f133010fd03470001ff3131e01c0450f0e04122f16af0440e08f2df410440497f0e4001440e0950df14404040412f1441e01c04f321ef00a7008021ef2e0fc0cf11ef0a08081e0fc490001ffa01c1cfc50f0b0f3a00fd085f09d4c04cf0f085f0061f0e061f61f09d09d0e0a61df3001c9d1c50f50f2e0b0f00307fa00010df0e09d04c04c6e0de1dfe321ef0e09d0f0f004c13f4c7e050f231209bf20200406121ef086b0a2d13f2d6b805fc0f050f100f300f1d7f9bf024202d20007f0022d86b072d13f2d13f13f0805fc0f050f 58))) (by decide +kernel)
def Zff : List Zl := Zo Zi 256 9 (unB 68 0xc08144804102dc082038141c04102d00c283c141c04102dc28203c141c04102d0000c0820c004102d00c083c144404102d0000c0868e804102d0000c0814e804102d00c3008201804102d00c2808201804102d0000c08681804102d00c08203c1804102d0000d90141804102d00c0838141804102d00c083c141804102d 15)
def ZlW : List Nat := [1397,15131201,8188032,2153,15155393,2161,906,1674,908,3023,1072,8,1804,1688,2356,3559]
set_option maxHeartbeats 0 in
lemma ZlX : Zg Zh Zff := capStepP ZlW (by decide +kernel) Zy (Zn 115 312 0 (Zb Zm 588 (unW 0x790b0f0097071e2dc9df22d0f7b11ef2e2ac22ac25b002f9990001ff05b05b002f05b002f907f207f25b202f91e01c09c5f0207f3c11ef07f2b321ef01d5b705b97f7d0097f0d10d00f7d7d04bbf0d0fd0f27d1b6df5b705b05b5b05b005b701c1c50f0d07d0e60001ff25b797f7d097f0411b0f0440e0807df4204404405b014405b05b0145b060405b4140e044001c04f321ef0100f300f1d7f9bf021200207d0e027d5b105b0e05b5b05b05b005b1001c1c50f00e1b0f0110e03e2ac0e25b011190001ff05b05b0115b010225b2110e011001c02f321ef21e0b0f3e0ae25b010e05b05b0e05b0e0225b212e01c001c0250f2011040fb0fb0f02b0f070001ff5c00202045b820df5b5b0300f80001ff005b5b820df5b5c05c05b820df0fd1e05c1c50f00d10db0fb0f01db0fecf0e00e205b530dffd005b5b005b5b530df5b025b530df0fd0e01c50f00e1b0f0110e03e2ac0e25b011e80001ff05b05b0115b010225b2110e011001c0250f21d7f9bf100f300f13b20a3f8bf25b13b5b5b1fdb3f05b5b35b1b3f5b11301c50f00d0e0b0f0e05c0e00e2ac1e223f04121ef225b0a0e05b05b0e05b05c05c0225b2a3e05b11ef05c05b11ef021421ef231209bf2acf200200721df05ba05b0e05b5b05b05b005ba1e01c1c50f100f300f1d7f9bf02120020e0215b105b0e05b5b05b05b005b1001c1c50f 63))) (by decide +kernel)
def Zfg : List Zl := Zo Zi 256 9 (unB 68 0xc4c08143418042d00c0838141c64042d00c083c141c64042dc08203c141c64042d0000c08144464042d00c0820144464042d0000c08201864042d00c0820141864042d00c0814341864042d0000c08201d28042d0007408141c045c2d00c4c081418045c2d0007408141c04a02d0000c08145818102d00c3008143404102d 15)
def ZlY : List Nat := [1397,8188032,11461185,2153,11723329,2421,3023,1674,1816,3833,1072,1048,908,1171,67,902]
set_option maxHeartbeats 0 in
lemma ZlZ : Zg Zh Zfg := capStepP ZlY (by decide +kernel) Zy (Zn 115 312 0 (Zb Zm 545 (unW 0x3ba0aa1fa1f06901ef3103b0070001ffe6f0e6f0c1f0720df00e9d0190001ff00f0f0e0e6f0e6f720df0061f2e09df4ff4f031209bf20200702d8086ba1f0a1f0406121ef0a6b80850f050f100f300f1d7f9bf024202d200102d8080a1f0a1f0e022f2df72d6b850f050f000f4203b7001f239f6e087f000e2010e04c4e03e20225cf5e050f20250f2310088f087f0e2104c066060e02239f6121ef2421ef011e097f50f050f013103b304c0e011fd04c00c1f90603e2010df22c1f30e03fd0e050f23250f2310030e04c104c0660060e0224aedf6121ef2013e050f050f31001e29d4c04ca04c006606003202010df00e261f1e09d50f050f50f201e2f110a1f3b60e0bbf6606040e0604ba2f4b04b4b6609ba2f099b0e09b89b82e0a2f9bf321ef004c4704c00400b4f00f60001ff0e0adf44d0f7b11ef40404000f0b00f0e4190001ff144000b344007404c3e04f4f03480670001ff707a1fa1f009d9d00dc9df0ee5df7b11ef0400f300f44af0403af04070f4f9e0bbf0e0e0adf44cbf00a2fcf11efb321ef01b2df0098f8e098f5e0ac0f4f0e084e0a7003b0e09d020faf11ef3e0a8e09d09d0a2e01c1e09d01c09d9d040f4c24c03e01ef2024c20faf11efb60001ff40f0f1e04c40b20df9d09dd31df004c0b9fb20df0e0b20df9d04c01cb9f0b9f3c11ef3c11ef0 62))) (by decide +kernel)
def Zfh : List Zl := Zo Zi 256 9 (unB 68 0xc0a24141c042d00c4c0838141c042d00c09d038141c042d0000c08b4141c042d00c0820b4141c042dc4c08203c141c042dc0978203c141c042d00c083994141c042d000740814601c042d0000c4c081444042d00c4c08201444042d0000c4c082018042d0000c304c1418042d0000074081418042d00c4c08201418042d 15)
def Zma : List Nat := [1397,8188032,15131201,15155393,2161,3023,3047,906,8,908,3819,1072,1171,1414,1821,1369]
set_option maxHeartbeats 0 in
lemma Zmb : Zg Zh Zfh := capStepP Zma (by decide +kernel) Zy (Zn 115 312 0 (Zb Zm 525 (unW 0x75ba17005b7609bf005b9b8060e05b0e60e060afc40749b066015f9b0e05b9b71ddf9b5b2e0fc9b05ba80001ff707318805b05b005b09bf005b002bdf0e0fc05b05b0075b06b808fc5b702d5b2da7009bf5b0e05b62e0fc00a71ddf05b0808fc0115b7116b05b7109bf005b9b8040fdadf005b40e04af074049b9b5b9b9b04079b02d005b9b5b2e09b00e1075b105b7d45b7d7d0fdadf4b3f105b03b1a20df9b5bb321ef12d0e9b05b5b7d15b7000f7d4403b02d05b700f47d40770001ff071005b705b8085b5b09bf005b0e05b00fc00cf11efcf11ef5b0708085b1c648dffc1e0d7f9bf3421ef06801ef0b6801efbe0741e03b2e075e082e05b03b10e010e05b4e05b0e029fdf2e034005b4e05cf005b7e05b1101315b05b21f01007d5b7d7d005b029fdfc1f0e05bb321ef15b2e07d5b01d1fd1011e2f315b03bfd0c5f305b060acf0034fd05b404720df0c1f305b03003fd0e0300dc10040f04c4c004c060e0e2f1e04c1e05c04c060e0a40ac0e04c0970001ff003af00a3e05b0e05c2e0141adf10e0a04c00a108bf36f1001f0dc14e0105b1101315b05b031df0100305b05b61e05b0e05b015b4e0 54))) (by decide +kernel)
def Zfi : List Zl := Zo Zi 256 9 (unB 60 0xc081448058a00c08144818058a00c0814341805210000c08681c0735c280820141c04cd00c083c141c04cd0000c08144404cd0000c08201804cd00c3008141805710000c0814c0063100c08141c059a3100c08143418642d00c4c08681c042d0740820141c042dc4c0868141c042d 15)
def Zmc : List Nat := [1397,8188032,3023,906,8,908,1804,11723329,3833,3819,3961,2421,1171,2082,3047,2924]
set_option maxHeartbeats 0 in
lemma Zmd : Zg Zh Zfi := capStepP Zmc (by decide +kernel) Zy (Zn 115 312 0 (Zb Zm 660 (unW 0x7b7b1c1c3b530001ff50f50f01f02f95e2f97b0f55e7f975c554b4b30e4bd0fdc0001ff4e4b5c4b9902f790e4b02f4b4b7b7b1c1c530001ff51c1c50f50f21f02fe2fb0f31050e4b09755d0f04b4b30e4b02f0e4b02f35e2f390fb0f55331a4f1d557f5c1f1abf50b5e7f390f01f55f0f34b21f1d4babf590f4b23f90f4b4b0e3531e61f378f61f361f4b91e2f11b0f174b3d0e4bbbf4b2b2e4b7d1e4b0e17950df11e4b30d10d0c9710115f3b3c03b73c7d13b1d90f40c3d32c2c4b87f4b1d3c0c8f3c4bfc0e4ba2fcf11ef4b4b3330df0c07dfc71100f300f71e1d7f9bf1154b74b17553d152d5357512b57121f7515f74b512b570e1756b19b50e17173131b0f12b313b90f10b2b34b3b4b14babf4b0e35cf3135cf34b31e2f31b0f12b311d01f34b12f4babf4b0e3c1fc1f13c1f34b00dc10040f00e2f00b0fb0f1e0b0f09b11ef005c020f09b11ef077f40001f1e001f00b3f003d2e09b11ef006af05c2e01e2f10b0f00c043d0e0807df00b077f4042b10403d11e06af0e04004e2f10b0f02d043d0e0bbf02b04ac47b11ef042b14401b2df4030e400442b1440034003d41e06af0e04006b41e0e2f00b0f00307fa007f0010df007f023f3e03d1e022f1e0660e060e03d61f3d2e022f3e023f050f2012f14401411074b0f0443d0040e04a3f00e40401e403d73d400400440e04f4f002e1007117d040033d0e03312f10e03b1920df01404a2fcf11efb321ef030130e03389b807d1e03f4f011013187010010071e03d3e0431df2e0403d13d06b80800f4f 71))) (by decide +kernel)
def Zfj : List Zl := Zo Zi 256 9 (unB 60 0xc081418049d32c280838141c048a00c283c141c048a00c0820781c048ac280820781c048a00d8c081444048a00c28081444048a00c30082018048a00c28082018048a00c082018b8048a00c2808143418d200c3008143404d200d3808141804d2c280814341804d200c0814941804d2 15)
def Zme : List Nat := [1397,2924,2152,1171,3023,7190032,906,3768,3494,1048,908,3896,7721472,2096,3047,5058688]
set_option maxHeartbeats 0 in
lemma Zmf : Zg Zh Zfj := capStepP Zme (by decide +kernel) Zy (Zn 115 312 0 (Zb Zm 382 (unW 0x760001ff04c4c5c4c0dc9dfacd0f00ac01f04ac851df04ac341e0104002f0403d06afb9f0ac00200001ff3b0d7536df2c2c77b7b841df70d10d00f0ca1f1536df7538df3dfdadf2c0c3c0ed0f4bd0f1b6df7e6f2cd8f680df3c741df90f0ca1f07d536df4b538df3dbbf90f2c2c90ffc0e39f4b39fe6f41f7d2c39f580df3b0d0536df2c2c830dfa2f3b90f011087f004c5c136df1e0acac34cac5030329fdfb9fd8f441df730df00d10d0c00538df02c2c00c0fcd0f04bf3f003e6f2cd8f480df5341df820df311540f4c14b4c55c20f0e54b54b63f4c55353820df4cb9f4aedf380df3c241df530df30d10d0c13c3c52c2c90f63fa2f0e4b5530df3e6f4aedf280df5b60001ff90f0c20f5548f348f12c3b5de0001ff4be6ff4ff4f90f34aedfa10001ff5c8f060dff0f0d0c0538dffc90f05d0f055f3fe7f23f00de0001ff0e0e6f578fa10001ff5c8fb20dfe7f540f4c34c55c4b54b4c01f0e50f0f23f54b58f063f4c5078f5b20df4c5b20df6e0001ff360df01100c00538df4c4c5f3fe6f578f0b10001ff970001ff0d090f58f4b90f63f4b507b7b770001ff75500f300f14b4b50e7f3b554b54b0dc9dfd0f0251df5ac90f590f4bacac830df757378f7 57))) (by decide +kernel)
def Zfk : List Zl := Zo Zi 256 9 (unB 60 0xc300820189c12c84081418049c12084081418049c120ac081418045c12084081418045c12074081418045c1200cec081805dc12c08143418048c11c0838141c06281100c08681c061c11c083c141c04541100c08144404541100c08201804541100c30081434053200c300820180532 15)
def Zmg : List Nat := [1072,3023,73,7190032,3961,1804,1427,908,906,3833,2924,2161,7721472,1048,67,5058688]
set_option maxHeartbeats 0 in
lemma Zmh : Zg Zh Zfk := capStepP Zmg (by decide +kernel) Zy (Zn 115 312 0 (Zb Zm 520 (unW 0x980df52021ef0001f36f040fdc9df0255c20f0e040c5f0e055c5b40f40f3b9df63f5c5c20fda9dfa3fd0fa3fb3fa4a20175b040f63f05c20f00a3fd0f00a3f04ecf04760001ff41e0104001f04005cac005b040f500f0fd0f00400f700f410403b041e05b040f500f0fd0f00400f700f41040cd0001ff041e0520001ff041adfe0adfd0f00400f0b00f41040daf04000e41ff4f041f41f05b0e2f055edf55edf68edf0c5c5c68edf2c2c0c0d63f0c23f063fa0d00dab0001ff1e069edf5cac41f41f00e2f3a00fd085f0e7f0f0f0c00c85f023f05021ef1e078f0061f4e061f61f078f078f1e061f0ca70c00c0e2fd7f8021ef538df7d7d0087f02c2c0bbf0fc0c07dd021ef0e00c07dfca00c8080a1f0a1f00fc0441adf116af0440e08f2df41044536df0497f0e40404400447b0e044014404040950df10e40404044100f300f141adfa0f0421ef04400fdadf008f2df1e07d0e0807dc0f0102d02d80831007d07d0e040041adf006af3e07d0e0340c007d8e07d0c0f3e014e07d07d4e0100141adf316af0130e0340c0485f030110033c3f0e031013fd01010c1f133fd010fd013ed5860001ff0e7f040fe2f005c02f0520f0540f0f851df040e04006af5c55c0780df5860001ff0011040fe2f0555c20f0e0751df040406af55c 60))) (by decide +kernel)
def Zfl : List Zl := Zo Zi 256 9 (unB 60 0xc281494180412c28143494180412c0815bf3818041200c0868f418041200c0821f418041200c081449540412c7008141964041200c300820b8041200c096c18b80412c0820a418b80412c08203c1864041200c082019740412c08203c1d28041200c08145819141200c300814349c12 15)
def Zmi : List Nat := [911,1397,2088,2988,7190032,906,3023,2356,1369,3819,3961,1821,3833,2,7721472,1431]
set_option maxHeartbeats 0 in
lemma Zmj : Zg Zh Zfl := capStepP Zmi (by decide +kernel) Zy (Zn 115 312 0 (Zb Zm 372 (unW 0x1c1c7b7b5b00d70d000f0cdb0c2c02c2db247fd0fe50df0dbd0f0d0fd0f20d0fd0f2c71ddf3db4f71ddf0c2cee5dfd0f1c910001ff7b5b0d0db2520251df1c5b0500f14c5c92f005cf10001ff1021df05b0536df03d13d0e0204c2c00278f71ddf3d1635df00800001ff57b7b5b00c0c01050e042f0c0271ddf3d050e01c1c3b820001ff5b04c4c06801ef4c555df300f5c5c4c7040f040f000fd0f0092f5c92f271ddf3db4f0771ddf71ddf0007f1c5b0d4c01f5c650001ff4c0d31fc9f4cb81df1f80df5af11efaf11ef2c020f5520f548f5c42fe0ddf02c020f1d0471ddf3d2c020f055c1c1c5b70c2c20f4548f348f102ce81df5db271ddf3d2c43e80df5b0c3b9df2c20f2c33042fd81dfa1f71ddfd80df7b670001ffc21dfd7f00f3db4f22f095c22bf3b57b7b5b00e4c01090042f00271ddf3d092071ddfb80df7b1c490001ffd7f00f447d5c0a2f2bf1c1c4d900001ff5b70c0c0d0d4cf348fcbf42f42fdb2c2c0d20f4a42f2c050b0001ff570e7f5e7f071ddf3d07f71ddf2c07071c1ced52021ef023f01f46f040f4c23f24c023f24c5442f0e04c4071ddf3d23f851df0e04c50 53))) (by decide +kernel)
def Zfm : List Zl := Zo Zi 256 9 (unB 63 0x302058106010486040a1b020c0209000c0821bc18041204581029b8300825b02050d370601048006040ba00c02090c0814491c18041200181040b03008240030205cf06010486040a2ca60c0209000c0815001804121810286a003008240031f052506010480069c0a4a0c0209000c301494180412 15)
def Zmk : List Nat := [1821,1397,2096,1048,4063,908,7190032,906,3819,1427,1804,2153,7721472,3051,323,2924]
set_option maxHeartbeats 0 in
lemma Zml : Zg Zh Zfm := capStepP Zmk (by decide +kernel) Zy (Zn 115 312 0 (Zb Zm 371 (unW 0x1c1c7b7b5b03cf303300223040f040f20f0f03f0ff0f0203d041f41f01cad0001ff7b5b3cf3240ff0f23f341f490df15b3b8f23055c25c5c0f0f30f0ff0f5c05c3d3030f0fc021efc021ef1c1c5b3cf0001ff3530d300f3e8df00fc9f3c9ff0f0dc9fc9f3e8df3d33d3ee9df1c360001ff5b33f0f4cf23f31c1c5b002140f040f0227095c2720dc9dfd0f0092ff0ff0f025c3db4f0e01c7f0001ff5b5140f2520da9dfd0ff0f13b290df3b8bf5bf40001ff0c0c0d312520f4622c2c0adb0562c02c3ddb0001ff030db1c1c5b70c0c0d0125227020f4a207cbfdb07022c3d031cc00001ff5b0ca1db20f2caee0001ff072c01c1c070001ff7a20001ff00d70d31002270481df0020dc9df0a20dfac0e02acac003d0037001cf40001ff070001ffa20001ff0da20df2c90001ff023f731c1c7b7b5b03b705505dc9df0502c3db4f0a0f1c1c7b7b5b03b70050c5f0f5d0f0d0fd0f20f3db4f0ee5df1c1c7b7b5b0561df70040f5020f0520f20f0dc9df050e0520f3db4f0020f0 48))) (by decide +kernel)
def Zfn : List Zl := Zo Zi 256 9 (unB 65 0x3642005060104800181510283008240c083910141804120006045a0a0c020900030c0f05060104800185078283008240c70081550180412000676041a0c0209490302050d06010440158102868300824020c0814341804120042040a1a0c0209031c02050d060104800e8102868300824000e081434180412 15)
def Zmm : List Nat := [1821,2893,8,3819,5058688,1804,906,3833,908,1076,1427,2096,7721472,3961,3803,2924]
set_option maxHeartbeats 0 in
lemma Zmn : Zg Zh Zfn := capStepP Zmm (by decide +kernel) Zy (Zn 115 312 0 (Zb Zm 428 (unW 0xadad5b03cf0b8fe2f0b0f0ca71dfe8f005c5c02c2c0c05c5c0b8fac0cac31facac231fac23f031f3e022f5cac7b7b5b10c0121e2f42120a20021ac0322f7b270001ff5ba1db2cfc07b7bc20001ff7ab0001ff013100e2f02120020021ac0e031001021ef1021ef7b7b5b011040fe2fd7f00505c20f0e0ac05ac5b4f0022f5c0021ef0021ef7b7b5b010ce2fd7f00db0c02c20ed0f2dbd0f0b4f0c22fd0f7b5b15c5cf3f41f7b7b800001ff55ba4fe2f5b0f0c511511550bb55e7f5f0f55023f063fa4f22f015178f053e2fe2f3b0f2e3460001ff47f1e30ee7f3d6f0ef0f3f81df3a23fa5021ef049f22f1e378f37b7be00001ff55b05b0f0c5103f0001ff051050e7f0f0f05023f0022f015078f07b7be00001ff55b05b0f0c5103f0001ff051050e7f0f0f05023f0022f015078f07b7be00001ff55b040f5b0f0c5103f0001ff051050500cf0f0c00c52e022f0150e07b3b5b5150bb10531f17b7b1d040001fffb0001ff041adfb0f0ca10b4f0b4f10920df078f0a0920df023f0e041f22f01a4f078f07b7b700001ff55b3e2f00f53961df30e51e3e7f5f0f53523f59322f1e378f3 53))) (by decide +kernel)
def Zfo : List Zl := Zo Zi 256 9 (unB 65 0x1b0c210205060104b9061081028300824000dac081418041200071a040a0c020900034f02050601048001bd810283008240e14700814180412061838040a0c0209030a1c02050601048d851e01028300824000e8c08141804120007a2040a0c020900030c670506010480018638028300824000c290814180412 15)
def Zmo : List Nat := [2924,3833,8,2893,1427,5058688,1674,3896,3803,2,1804,7721472,2921,7190032,2153,3555]
set_option maxHeartbeats 0 in
lemma Zmp : Zg Zh Zfo := capStepP Zmo (by decide +kernel) Zy (Zn 115 312 0 (Zb Zm 334 (unW 0x5b0acf40fb0f5c20fda9df4cff0ff4f15b03af40f5b0f5c20fa51df4cff0ff4f13bc5f5bcd30233c300f13c103c9d5063ffcbb593cf3f9d59dcd03fc5b0e020c0c0013c0e09d0e03c293c9d09d041f41f003bf70df5bcd3023cd300f146f10b0f9d5063f7bb593bf3f9d59dcd03f3f5b0b8f0b8f048f2001e8f00b0f555df2e0b8fcd29171dfe7f0e7f041f41f00870df5b1cd15161df9d15b10a0b0f55cbb31f515b31fb0f3c31f9d4421ef0b0f5cc9f31f9df4f5b0205501ef2001100b0f0c9d001219d09d041f41f006901ef5b0b8f2b8f03cf0a811ef202001e8f00b0f0c5c5c0e0b8f1231f23f031f041f41f0e05b000c0c040f0d7f000c505c20f000c963f542f42f5000c00c648df648df0b9f5b0e040f40f48f0b0f0c503e8df0020f00b8f963f542f42f50e0f4ff4f0b9f5bcd300fb0fabb9da63f0ed0f231fd0f9d59dcdad0f 41))) (by decide +kernel)
def Zfp : List Zl := Zo Zi 256 9 (unB 63 0x302082d060104800618101e0c0209000c28203c180412185010407830082431302080f0601048604bc101e0c02090c0820383c180412d81860502830082400364d305060104b6069c040a0c0209000e1408141804121b90601028300824003d202050601048006a4040a0c02090c31480814180412 15)
def Zmq : List Nat := [1821,3539,3896,3833,8,7190032,1804,2893,2988,7721472,906,2924,2096,2153,2,1427]
set_option maxHeartbeats 0 in
lemma Zmr : Zg Zh Zfp := capStepP Zmq (by decide +kernel) Zy (Zn 115 312 0 (Zb Zm 320 (unW 0xd30001ff13ba20001ff340001ff11e2f3dd7f0e6f33d13de6f0e6f1071df2042fe6f6213db4f10103132ca90df57b7b5b621df1153dd7f0140f5c20f5042f55653db4f550b9f990df3c7b7b5b521df13dd7f01d4edf0c52c20ca2f0c25253db4f3ce6f0c2ca2f3b7b5b002c52790df7b231df1a0fb1adf3b60001ff690df7b131df3db4fd7f1640001fffc0df7b5bd7fdb2c51c5b0ce50001ff0c40f2b0f5c20fc9f2790001ff0c1c1c5b03cf0e0b0f0ca71dfe8f005c5c02c2c0c05c5c0a0c31f231f23f031f3e02c1c5b0110cb0f5c4cf3970df51c1c5ba4f3005d4edf03531512b0f0c0c42f0c5f3fa4f0353e6f78f1c5b010a40f5b0f5c20f4cfb51df1a70df51c1c5ba300540f03531512b0f5720f0e5263f55a0353ab9f1c1c5ba200a3f40fb8f40f40f03b8f177f10b0fab8f5c55c5c020faa412d6fb60001ffc90001ffa03ab9f1c5bd61df040fb0f55c20f77f 43))) (by decide +kernel)
def Zfq : List Zl := Zo Zi 256 9 (unB 60 0xc700820180412c28f0082018041200074082018041200c09c02018041200c090820180412098088020180412c2808802018041200c30096c180412c300820a4180412c280820a418041200c30086818041200c4c086818041200c7c083818041200c082038180412c28082038180412 15)
def Zms : List Nat := [1821,2893,3833,906,8,7190032,3961,3803,1418,908,1369,2924,7721472,1427,1804,1076]
set_option maxHeartbeats 0 in
lemma Zmt : Zg Zh Zfq := capStepP Zms (by decide +kernel) Zy (Zn 115 312 0 (Zb Zm 337 (unW 0x3b15b121d4edf23e2f1e16155c5c0155103e6f136edf3b5b0d4edfd4edf3c2ca2f31f04a0df1531df1b4f0141adf110b4f110e01404920df0103b4f041f00130e033a0df55b33cf348f48f348f3e2f5515150510b8f9271df2330333b55b3323e2f551510e5031f1233033d121efd121ef5421ef5421ef13cf1107d8df3cf48fb8f3cf7d8df41f41f080ddf3cf031d5bb8f3cf3c2c5a2f01c1c5b4311440fe2f4255c20f454acac240ac4434345c3b5b13b9df0140f20f5c92f3d50001ff5b13b9df01d4edf2c92fa2f3b55b0011040fe2f0255c20f0e0acac200ac4010e055cc00001ff1431df00110b4f1e2f0169edfb4f0e0b4f0269edfb4f0ac0636df00174f74f9bf9bfe2f055edfa00d7f0d7f002ca2f00d7f0d7f022f0a0fb0fa2fb40001ff3c1d920001ff5b721df2de2f02d3122d12d622c2c0a2f2d52d6b4f22f3c03a2fb40001ffed0001ff5b0db2c2cdb 42))) (by decide +kernel)
def Zfr : List Zl := Zo Zi 256 9 (unB 64 0xcec300818041200ec308408180412000e382808180412000cec2808180412000d447008180412000c302820180412000c304c2018041200c40c08201804116c0c300820180412000df80820180412000dc408201804120c3084082018041200308408201804120000840820180412fc0c280820180412 15)
def Zmu : List Nat := [1821,4063,3833,7190032,1048,1804,1816,2153,908,1158,1427,3961,2924,2893,7721472,1076]
set_option maxHeartbeats 0 in
lemma Zmv : Zg Zh Zfr := capStepP Zmu (by decide +kernel) Zy (Zn 115 312 0 (Zb Zm 383 (unW 0x1c1c5b0e01100540f568edfc1ddf005ac0acac63f050010e01c1c5b005540f68edfc1ddf005ac0acac63f05011e01c1c5b0e0103cd4edf538df68edf02c2c009dcbf3ccbfd0f063f9d09d0e0e6ffc1c1c5b0e0103c55edf538df68edf02c2c009dcbf3ccbfd0f063f9d09d0e069edffc570df15b1e1d4edf13c500f5061dfd25df15d25df5d25df1e1e6ff3f3b63f5b0d4edf040f2022620f00a2f202f30df04e6f0063fa2f290001ff0a0df640001ff0b4f11040f0b4f300e6fb4fa1fa1fd6f600e6fb4f0b4f040b4fe26df00820df2d332d314e3112d1c3f2e31dd25dfa7b2e3371df9d25df390e349f33b4f0e3e2f3e2f2e3fa0df5b0471df140f20f4cf2f0f33b15b0011040f7d8df100140f10d25dfd25df040fd25dfd25df002040fd25df041f41f0040f13b15b130e140f031e1213e8df1055a2fa2f25103113e01efba0df5b040f40f520fd51df1aa0df55b040f00e520f0e0c51df0404010e053b15b140f01e100e100d25df01404d25df500110e0110e048a0df5b0171dfd4edfd45df2ca2f9d4ddf 49))) (by decide +kernel)
def Zfs : List Zl := Zo Zi 256 9 (unB 60 0xc700814c004120c40c081444041100f58081444041200354081444041200c70081444041200074081444041200c0b501444041200c09081444041200c08b41444041200d8c3c1444041200c283c14440412c08383c1444041200c300868e8041200c4c0868e8041200c086a5ce80412 15)
def Zmw : List Nat := [2344,1821,3833,2893,906,1804,7190032,3961,3283,908,1171,3819,3047,1113,7721472,2924]
set_option maxHeartbeats 0 in
lemma Zmx : Zg Zh Zfs := capStepP Zmw (by decide +kernel) Zy (Zn 115 312 0 (Zb Zm 436 (unW 0x1c1c5b44004fd01effd01ef100c45c5c0807df10e4f3ff5fdf404f3f333d31337d0e37d7d3d3110c1c0f1e33d3aa0e37b1e33d33c0001ff93dc9df13303349f33d6e31c1c5b2e015fdf15fdf28fdf00c0c028fdf020c3e8df000c00c0b8f5acac20cac50e029fdf3e01ef1c1c5b015fdf2e00c1e00c1e0140c0e0ac1e03d029fdf5e01c1c5b12023100c55c5c0115f3f5103f3f1c1ce30001ff3e00c5e0140e0ac2e03d0041f4e01c1c5b03cf028fdf0c28fdf028fdf028fdf538df0c151e00c0e0b8f0c9b71df2ac000c001c1c5b332051510550331f12ac33033b720001ff1c1c5e0001ff0133d13d02d02da1f02d2029fdf2002d02ac03de26df02d03107b7b1c1c5b02d11015fdfa1f02d587f5c136df1e0acac2d87fac53db4f2d02d29fdf5c7b7b1c1c5b02d10ca1f02ddb0c02c2c2d87f00ed0f2d0f03db4f2d0cd0ff80001ff7b1c5b0d7fdb2c2d03b55b0011040f3d0255c20f0e0acac200ac43d010e055cc00001ff15f0001ff0011013d01b4f1e02b4f0ac03d636df001320001ff1f11df05b03d2d03d13d0536df0536df0202c0ac0acac278f3d1635df0041f 52))) (by decide +kernel)
def Zft : List Zl := Zo Zi 256 9 (unB 63 0x30a6da405070104800605b00a0e0208800e3808781c04120019d810f038082433c02081e070104860440103c0e02090c0820a4781c04121b581028f038082431c02051e070104b678040a3c0e02090c290814781c0412001a8812a03808243511c025407010486380410a80e0209000c7008175c0412 15)
def Zmy : List Nat := [1821,2986,1414,3833,2088,3803,5058688,3819,2893,2921,1171,3957,7721472,73,7190032,2924]
set_option maxHeartbeats 0 in
lemma Zmz : Zg Zh Zft := capStepP Zmy (by decide +kernel) Zy (Zn 115 312 0 (Zb Zm 250 (unW 0x5b4c3d04c7d7d5c3d03d0113d33d100f101e221ef67d7d3d0e067d0fd6df69d9d3d05c00c0f69d006000f142f42f3d1042f42f4c9042f07d632f042f6049f03d1008012e042f1b321efb321ef0e088f9dbbf05c0ac3c0eac02ddf88fac1b2df088fac7421ef7421ef1e09dbbf05c0ac3c0eac02ddf7ac1b2df0fd01efac3b2421ef3c88f88f7d9dfc440dfa2f03b2421ef3cf3c7bf536df97d9d3e01ef39ffca2f06b0001ff2421ef3b9df88f7d88f7d9d9d3d39ffca2fa1f46f5ba3c230dff3f5ba3c90230dff3f4421ef900f5cc9fda9dfda9df5bd7fd0fd0f3b16421ef6421ef1b0f17d7d9dbbf15c170dfa2f39f39f4c7da2f39ffd8df141f7da2f21f6421ef4c4c34f2421ef4c14c36edf235df5b11004c4c500f109d505c114c54c7df3ff5fdf101f3f 37))) (by decide +kernel)
def Zfu : List Zl := Zo Zi 256 9 (unB 72 0xc081448f404120003680c08681c04110000007408681c041200000f6408141c041200c40d0408141c041100000da408141c041100000de19c141c04120002180820141c0411c40c280820141c041101800c0838141c04110000ac0838141c04120000740838141c04120001840910141c04120184083910141c0412006c083910141c0412 15)
def ZmA : List Nat := [1821,2986,1137,3833,2088,1674,7190032,2421,3023,3961,2924,902,262,3957,1171,5058688]
set_option maxHeartbeats 0 in
lemma ZmB : Zg Zh Zfu := capStepP ZmA (by decide +kernel) Zy (Zn 115 312 0 (Zb Zm 517 (unW 0x7af5660001ff050f50f5b04ca1fb0fb0f4c14c2c4003d73d02d02d22f022f20220dc9dfd0f0042f42f442f42f78f07f07f023d4c22f0635df5041f41f07f2e134f0e134f0e17b19d1fd6df19d1991e142f19119988f119940e13d7e19421ef150f50f340001ff404110440e04104401e40403d4041f00140e0450f50f5b000d00d5501ef5501ef6801ef20c0c0a1fa1f0e00c9d9d6801ef22c2c087f00d9299086b6901ef30e130e15af15af4e149dfd6df9d3a2d770001ff1850df042feb42fa42f42f9a80001ff42ff3f42f03d132d42f3ae19d1c0f115514af1650df1142f1142f11d42f51f3f142f5240df13d18186e142f150f50f3421ef3421ef00c0c0d5501ef5501ef6801efa1fa1f000c09d9d6801ef87f2c2c0c200d0c12536df000c6901ef03e30047f1330400330e03346f10e0c8f1300e3042f4a2fcf11ef8421ef042f300339b00801e397f0300309b042f3191a47f88f1221ef2c1cf371df9a2f90d733a7970d74f3ac0f9dfd6df9d32c2caafcafc7fcf703da322ffc1d01f50f50f5b05501ef710107700c0a1fa1f09d87f02c2c0a1f0a1ffc704a1f0a1f03d6901ef0022ffc1dc10001ff50f50f5e0001ff0710041adf1e02c2c00fc1e03d41f837022ffcc021efc021ef50f50f4421ef4421ef0d70d00f00fd4edf0da1ffd8df88f00ffd6dfa9d9d00fa0e4cf48fc9f4cf3d73d7322f4cfc021ef3b50f4421ef0d3cf2c9dfc3dc021ef1e0001ff50f4421ef0d73cf2c9d368df 68))) (by decide +kernel)
def Zfv : List Zl := Zo Zi 256 9 (unB 60 0xc30081434dc04120980c08144804120bc0c08144804123700c08144804120fc0c08144804120a80c081448041200c7c081448041200c30081448041200c4c081448041200c08f81448041200c0814c848041200c08176c48041200c0814491c041200c30081458041200c301434940412 15)
def ZmC : List Nat := [908,1691,1048,3807,1816,1804,3051,7190032,2153,2151,2924,1076,2165,5058688,7721472,906]
set_option maxHeartbeats 0 in
lemma ZmD : Zg Zh Zfv := capStepP ZmC (by decide +kernel) Zy (Zn 115 312 0 (Zb Zm 484 (unW 0x660001ff5b3e8df7740f4f0f23fe8ff0f7af211df5b07d8df900a1fa1f040f0740f40020e04041f41f02d83f97af55b90bb950d3b9df90592925909acac20dd0f099083f83f9983f83fe2f901f97af55b90bb950d9200f555df953e01ef939acac20dd0f5992c002f0e983fe7f9e7f7af55b90bb950d9209212555df153e01ef909acac20dd0f0992c09983fe7f9e7f470df07afa00001ff5b0e00d0049f0749f400249fd0f004b16df90e0907af55b003b7040f0d5d7f00540020e04002f0e06af83f5ed55b007f0001ff7040f0d0203e01ef20f0540020e040002f0e083fb9f57af350001ff730001ff00581df700d70d0a1fa1f0e0704002ee5df0040a38df0083f7f4f350001ff07af55b00d0702d02d22f6af020240d0f0e0acac243f1df0057afca0001ff5b003b9df90a1f40f040f000f702000fd0f0092ff0ff0f92f249f22f83f007550001ff07af55b00d0702d02d027b9f40d0f0040acac22c83f635df503bc01df5b755555df957740f040f5227092fd0f792f92ff0ff0f92f249f83f77091eaf11ef020f0dbb0d020f03e01ef2c02c020f020f40a402c02c0e020f020f091df040020f083fb9f00f40001ff57b7b5b550001ff520f720f520f20f5040f50f0f550656583f20f351df5700 59))) (by decide +kernel)
def Zfw : List Zl := Zo Zi 256 9 (unB 63 0x30c0a050d0480000614040a240900000c3008145812d8185010286830240031c02050d060480000604102c0c09000c0814594c181200185028692830240030c0a050d0104800618260a1a02096c0c300814340412001b88102868082430c2102050d0104801842040a1a0209000c300816940412 15)
def ZmE : List Nat := [1821,1048,4063,906,908,7190032,2153,3896,1804,1076,2924,3555,1427,5058688,2893,3051]
set_option maxHeartbeats 0 in
lemma ZmF : Zg Zh Zfw := capStepP ZmE (by decide +kernel) Zy (Zn 115 312 0 (Zb Zm 483 (unW 0xbe11ef720001ff5b1e0f0f0e023f025e0552fe8f0d0f020020f060f30df0cbf8e0cbf021f01e7b11efdc9df1e0d0f1e0ac0e0d0f05702c2cac0e0d0f022cbf20007f00ee5df0d0f1e0140001ff01eaf11ef0e020f0bb3e020f0e0a70acac2c0e020f001f0ac3e020f2e007f0050f2cf5bf0f54cf50cf3f0c9ff0fa47f36edf023f36ff3f50f50f2cf55ba4ff0f200f50f3fc9f15f3f010f3fbb553601ef3601ef5f3f00f23fb81df05a4f0dbff3f5f3f3bb10001fffcf370001ff5bc10001ff00c553b02d5f0fac5fa2f02d56020fab0001ff60062c2ca2f00a00c00bb0001ff90f4aedf090f004df00001ff5b70c538df4cf7acbf2da3fac00c50ce81df57020f7a2c2cac500c07f0707af0df57b7b5b02d2d5d0fd0f2d02de50df05d0f0c538df538df52d02d252b4fee5dfd0f5d0f0ced63f50f50f5b0040f20205c20220f0640191df405b8df02f30df040e0b9f63f006b11efc30001ff9021ef9021ef930001ff0040f00a1fa1f05cb4f0b4f3b0c8f40f0fb4f0b4f0e040e020fb20df050fed50f5b4af40f5c5c220f4cf23f2b0001fff0fed550f50f5ba4f540f00c0520c3e8df1521220f0e50f0f23f520c00c50a4fab9f50ed50f5b555df40f40f55c75c20ff0f950001fff0f0ed550f50f5b040f0508a0001ff055c20f0540e51df04f0f0e041e0b9f5050f50f5b4555df1440f255c24220f4540f0facac2cbfcbf44ac0ace7f4e7f4b9f07f 66))) (by decide +kernel)
def Zfx : List Zl := Zo Zi 256 9 (unB 60 0xd0c08143418060000c081418048d00c08143418048d0000c08681c061d00c0880141c0455c280820141c045500c08a4141c045500c083c141c045500c0814c81c045500c0814601c04550000c08144404550000c08201804550000c081418045500c08141dcc045500820141c045535 15)
def ZmG : List Nat := [1821,1397,906,15155393,1804,5058688,73,3023,3299,15198044,908,2982,2924,2161,3283,1113]
set_option maxHeartbeats 0 in
lemma ZmH : Zg Zh Zfx := capStepP ZmG (by decide +kernel) Zy (Zn 115 312 0 (Zb Zm 570 (unW 0x5b07b7b301df550f50f0e2fa1fa1f83f310105001050e7f78f83f0f0f2bf041f05023f0e03be2fa0e0a0e0a24f024f85f85f085f0010f10f0e010f1e010f05e2f50e0a53b3b00c5f50e85f500e7f50b3f00f0fa63f00585f50023f05021ef003ba0e03b061f61f78f1e061f414d9df1142b41448b2df42b2b24f4536df4475f1ac1e43b144950df11e43cf3e421ef030e00c0f111eff111ef110030e00c0330e01030d40c043b144103000e1008180112e0300d10d0c3c3b0e03b03c021f03c7d0dc11efdc11ef0536df0538df02c2c087f1e0d6f00fc24f04dc11ef1e00c097ffc31101e132e10133d33a3301311eb311d350dfeb140e13a31e180e31331130113eb0e104b5dfe021ef1002b2b110040fdadf00340e02b0eb401f041db3f4410400970001ff101080312e040e07bfd421efc421ef0e05501ef05501ef4e08b2df4e031007d00eb8e07d085e00c0e04b5dfe021efb421ef06801ef36801ef2e087f6e0a41e058f6e00c0e085e0110e0a1e010f0a1024f1085f00d6f14e01eb14d9df0e12beb11d01feb1b3f24f85f24f157f1fd1c1f1fd1fd1014d9df10e0a0e0a1024f2b1085f0010f10e0c1f1e010e07d0a421ef4e03b2e00d10d3e0a421ef2e0ec9dfaea1df4eb5df0ea1df0e0ea1dfea1dfa421ef02b2df0ea1df3e097f1e080e0ea1df2e03b141e0443b10e0591df1150df004dc11ef040e09b9b97f2e09b02e197f104014 65))) (by decide +kernel)
def Zfy : List Zl := Zo Zi 256 9 (unB 52 0xc09fc38141c0600d0c0814440600d0c08201806 3)
def ZmI : List Nat := [2161,2924,1816,2893,3769,8,1171,7190032,1674,3051,3283,3047,908,7721472,5058688,1369]
set_option maxHeartbeats 0 in
lemma ZmJ : Zg Zh Zfy := capStepP ZmI (by decide +kernel) Zy (Zn 115 312 0 (Zb Zm 70 (unW 0x5b03bc90001ff3d710081e087f02c2c00fc0fc005b00fe087f2e0342e0ac0e05b1bc0001ff10110100e2f3b16df10110130e04c0034040450 8))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZvX : List Zl := (((((Zhy ++ Zhz) ++ (ZhA ++ ZhB)) ++ ((ZhC ++ ZhD) ++ (ZhE ++ ZhF))) ++ (((ZhG ++ ZhH) ++ (Zfb ++ Zfc)) ++ ((Zfd ++ Zfe) ++ (Zff ++ (Zfg ++ Zfh))))) ++ ((((Zfi ++ Zfj) ++ (Zfk ++ Zfl)) ++ ((Zfm ++ Zfn) ++ (Zfo ++ Zfp))) ++ (((Zfq ++ Zfr) ++ (Zfs ++ Zft)) ++ ((Zfu ++ Zfv) ++ (Zfw ++ (Zfx ++ Zfy))))))
set_option maxRecDepth 16384 in
lemma ZM : Zg Zh ZvX := (Zc (Zc (Zc (Zc (Zc ZoL ZoN) (Zc ZoP ZoR)) (Zc (Zc ZoT ZoV) (Zc ZoX ZoZ))) (Zc (Zc (Zc Zpb Zpd) (Zc ZlP ZlR)) (Zc (Zc ZlT ZlV) (Zc ZlX (Zc ZlZ Zmb))))) (Zc (Zc (Zc (Zc Zmd Zmf) (Zc Zmh Zmj)) (Zc (Zc Zml Zmn) (Zc Zmp Zmr))) (Zc (Zc (Zc Zmt Zmv) (Zc Zmx Zmz)) (Zc (Zc ZmB ZmD) (Zc ZmF (Zc ZmH ZmJ))))))
def Zfz : List Zl := Zo Zi 256 10 (unB 68 0xc0814601c0410250000c081444041025000000c08180410250000c0820180410250000c08141804102500c08141c64041025c0820141c6404102500c08141dcc04102500c08141c045410250000c08141c04882500c0820141c0410e100c0814601c0410e10000c0814180410e100c08141c045c10e100c08141c04a010e1 15)
def ZmK : List Nat := [1397,2096,1816,8188032,8254674,3023,3051,3833,1674,2924,2982,908,6361600,3559,1072,2147]
set_option maxHeartbeats 0 in
lemma ZmL : Zg Zh Zfz := capStepP ZmK (by decide +kernel) ZM (Zn 115 498 0 (Zb Zm 998 (unW 0xfb165d0fe6df2b7e21ef056f356f66061e0d50001ff6602060a1056ccddf96f607b0df62060010044f009b031e01a11e821ef015621efdb6e821efe821ef2b6e4fe4f2b6096f0852df02b01eb115d62b16eb63b6633f2b33f6eb23b21f2f96f2233f2113b144f16c90001ff6c80df2e30001ff11e821ef2b15621ef22e4fe4f2296f6752df391df2b111cf4af690001ffe60001ff7c3afa60001ff12f257f233f212fc1ff6fc1f58fc1f860001ff2cc12f2b04fa90001ff2b172df6621ef8621ef296f440001ffe1fe1feb0001ff960001ffc1feb12b13b12b1c5f2beb17cf80001ff270001ffeb23b233f211b90001ff12b1e60001ff2bc1f158f1a80df2a20001ff110921ef2b16621ef6621ef222b2b652df291df2b11eb12b13b62b1c5f6eb67c3b6eb23b22b1f2f96f2233f211b3f12b1c1f658f6980df20b11e821ef2b15621ef226621ef6621ef2296f6552df10f2b110135d0c2f002e21d3b223019b9b03b0bd0c8f69b02e296f2e2ccddf96fc2f2c921ef229b030a0f044f00222f5df5d21ef22331e821ef015621efc2f2e4fe4f0e29b03396f2889b033103b5d421d1212f12319b5bdbd01ebd3b69b1e2ccddfe621ef229ba0f0bdbd344f2f5df5d21ef23e821ef5621ef5621ef2e4fe4f29b309b09b0165d0c2f002e23b6223030f130f6607c480df7c0c2f2c2f2e29921ef296f296f0e26296f96fc2f2c921ef296f2010044f00229b03096f0e2a110010821ef0821efc2f2e4fe4f0e2452df02b010135d0c2f0031e03b185f03404bdf2f96fc2f030301d10e9b01044f244f03020609b0239b0bd39b0bd044f9b44f0bd09b0bd09b0bd0e3110011e1f4c2f4220df3130e096f0bd3bd33135d12b12b0e3abf301f2babf2b34b1cf4bbdf2fe621ef4b4b34b33bd344fbd0e3bd0e31e821ef2b15621ef4b4be4fe4f2b312b2b8bd2bbd02e3007135d0400355f0e0333b10e0a3f1303304f2f6b21ef6cf03005d6df3f721ef39b00806b36b344f0300309b033c721ef3003383805d09c009c03ec0300fb0e0df21ef056f356f1e055f7e0741e012f3e05d6df7f721ef1e0e1f0e080806b4e07c721ef0fb0e09c0e08009c00ec1e01cc30e0307c00310a3f3b103b005d6df0bf721ef310f00e1f00b000b010f030bc721ef30e0e1f9ce1f009c01ec00b007c4907c00455f07c0e0d6f044d3f1721ef404040e0f3e0f0e446f1440033440e05d6df9f721ef45dadf491f00e1f09004040484806b49c721ef47c0e09c009c04ec0448040e0cc2e055f0e086f0e04cb481f00f2f6b21ef6cf0b63df0039e05d6df9f721ef1e0e1f5e0cb080806b09c721ef1e0e1f9ce1f009c0cb0ec0e09c9c80e0 121))) (by decide +kernel)
def ZfA : List Zl := Zo Zi 256 10 (unB 68 0xc08141c0410e50000c08141c0454250980c08141c04102506c0c08141c0410250a80c08141c0410250c40c08141c04102500c2808141c04102500c4c08141c04102500d0408141c04102500c0880141c041025c280820141c041025c4c0820141c04102500c08a4141c04102500c083c141c04102500c0814c81c041025 15)
def ZmM : List Nat := [1171,15198044,1137,15156434,7190016,3047,906,2924,2161,1674,908,3023,902,3559,1332,3573]
set_option maxHeartbeats 0 in
lemma ZmN : Zg Zh ZfA := capStepP ZmM (by decide +kernel) ZM (Zn 115 498 0 (Zb Zm 1059 (unW 0xeb13031ef1c2f1c2f13031ef2b227c223031ef2a3f2b3e23031ef2c2f0e21146f13031ef1950df11e23112b13031ef260f60f0e260fcb22882b11eb0e1dd21ef12b24f124f85f101f2b85f2beb11d24f1dd21ef2b24f24f9b80f19b19bbd9b19bbdb40df12b1ab2b2b1e62df2bdd21ef185f220df0e2b1452dfa621ef2bf7f37d21ef3306056f30f0fdfc2ff011ef00203031e0d60001ffeb303023e0f33043c2f03030a0fa0f3003070f3e033010e3e0f301c2f4e4fe4f33060f96f0ab0eb00e37c7c590001ff3e0f1e3c2fc2f633e0f3c2f1a2211f11f0e2e0f1e23beb22116df29d21ef22a5f22c2f2a5f223325f25f6e30e2a5f260f60f3313e3eb1c2f2e4fe4f0e260f9921ef2b40df3eb0e301003306030c2f00203031e03b1303020e3043c2f0305d6df38d21ef39b0e0300309b03883011e301c2f4e4fe4f33060f96f0889b00e3133132361e3c2f1125e3560001ff11e321e3eb0df93c2f1de32b313032df0e1cc1c2f13e3a96f1b40df311e3030f130f21f0a80001ff3c0103bf6f60c2f001e26c6c2e2a80001ff950001ff0e26d3e2c2f2c921ef220330df9b032e00e26d2cd01f3c6013c57f03cc2f2e4fe4f0e260f96f2ab046f0330df30b90001ff19b9b011309b06005fdfc2feaf00302061e0a80001ff770001ff720df0349b029b04bdc2f0309b038e6df5921ef8821ef08af00cf7df0e025f0e319b019b01c2f4e4fe4f720df3060f96f0889b03301100e10c2fc2f2060c2fc2f10040206099bdf0e0060001ff2b750df0eb46024fb0df041c2f040019b030070f3e04032df1e1c2f4750df42b40096f0ab02b01f7f37d21ef3311c2f1fb1f821eff821ef116131367f3523613560001ff1550df1330f1c5f7c5c8f1211c2f1331f3131133c0df19b13310e3130b3131e1250001ff2e1c2f1e4fe4f13160f96f1d52df0e13330f130f3c3b1013b1d3c03b36f3c13b1d6426c6c22e80001ff3c2b90001ff3c26d2e29b30180df3c330df6d050001ff613c2e4fe4f260f60f0c52df03c3119b1319b09b21f9b101cf9b605fdf4eaf263e80001ff103b1720df9b249b8e6df5921ef8821ef0bdbd38afcf7df25f39b14e4fe4f160f60f09b09b311eb1e131c2f1121610e3050df23613260001ff1050df1eb318b0df92feb1211c2f1392f33139b13310e310e31e11e3c2f1e4fe4f131cb60f96f1b52df0e13eb11e0f3e0feb1e12b2b11522b21655199bdf5525651560001ff2b250df5eb13bc5f546fa3f251dbdb5db113b70f19b4a0001ff30e151d80df147f115112b5db1e4fe4f2b51cb60f2b2ba52df491df2b11011b06df38e21ef3c2f00f011efebf011ef06031e0590df6602060e0f31092f6c2f0eb620300300c2f009b031e00e3e0f101c2f6b40001ff616e4fe4f13060f96f0952df0103 127))) (by decide +kernel)
def ZfB : List Zl := Zo Zi 256 10 (unB 68 0xc0814601c0410d90000c0814180410d90000c0814180411590000c08141804104100c0814341804104100c0814601c04127d00c0814601c04112d0000c08141804112d00c08141c045c112d00c08141c04a0112d0000c08141c04105100c0838141c04105100c0814601c041051c083814601c0410510000c08681c0410e5 15)
def ZmO : List Nat := [1397,1951,7190016,906,2356,8324046,12653056,3833,2924,3961,3299,262,2153,1072,1804,3047]
set_option maxHeartbeats 0 in
lemma ZmP : Zg Zh ZfB := capStepP ZmO (by decide +kernel) ZM (Zn 115 498 0 (Zb Zm 944 (unW 0xfb0e09031ef037e020e0a14f4014f0014f0b3f014f14f20ca3df001b0e0a0f0062f080a0fa0f6b0062f007a2dffc21ef00a0e060f0060f0e060f60f8011fe4f11f1e0ec1b00dc0b0e00b0e00b14f2014f23b970001ff14f258f12f21b00b0a0f0062f0062f007a2dffc21ef0b20b0b0060f0060f011f5621ef11f000b0bec1b20dc0b0e00bdc006c00bdc057f3b3b071f71fb5ff80001ff000b0e0f921ef000f5dff921ef0b000e0b0060f0060f060f0b010f5621ef060f6f470001ff36f6c5f6f0edf36f61b21efd6f6a5f36f71f22821efd6f71f271f71f33f33f2821ef271f33f08f2821ef1b21ef236f61f21f61fdaf62f6b5f3b62f62821efc60001ff71f20ba90001ffc60001ff590001ff60fdf0df260f60f225621ef1b21ef22821ef6062df10f1a0001ff470001ff61f270001ff55656490001ff53becf090001ff5760001ff50e33f566f0edf56290001ff56a5fc60001ff71f2790001ffa3f71f271f71f33f56208f62221f61fc8f5562f6f80001ff53bf50001ff61f61fb5f562f6d90001ff301df71f23c1dfb01df5560f5260f60f225621ef5621ef2266f52df5f0001ff1a0001ff46f50fbfb30f030f00df21ef056f756fbe053f741e03b2e01b0e0ce21ef00ce21ef080ce21efce21ef0e08af0025f075e060f0060f0060f1b00fb00e1f0ea6dfbe21ef9031ef03be0a41e01d7e0da2dff921ef00806b008af0e0a5e060f60f0e060f0062f9c0e011e1f0eb6df000b0e00b1001f2b1071f3b0010e0da2dff921ef0b008af0010b10e00b060f60f0b060f10f062f9c60049e1f0eb6df0040070f0012f09af44d3f0a21ef4071f404cb030e42b144000b3440e0491f0e0da2dff921ef4008af014f04806b4940e04060f60f40060f414f09c9c448062f9c41e0e1f0eb6df3e02b3df0e09af4481f00ccddf0d21ef6cf00cb030e0d5f0d5f9e0da2dff921ef0e08af014f00806b093e060f60f0e060f014f060f60f0062f9c001dfbbbb3f6d5f990001ff6db6db66460001ff612f6ddb21fbbdbc8f96f6c921efdb612f15f3af15f36f62f6db62f6460001ff6ddb30a0001ffa3fdbbbdb66ce4f6cdb660f96f68960001ff15f470001fffbbbf6fdaf3be60001fff6fc8fbbbbb3f6d5f770001ff6f6f1cf66db6db6dbdb6c6c0e6070001ff612f6ddb21fbbdbc8fe621ef6bbdb612f15f470001ff15ff6f36f15f15f36f62f6db62f60d0df6ddbb22df490001ffcc0dfdbbbdb66ce4f6cdb660f60f66691dfe50001ff15f0fb7607e21ef0b90001ff66061e0606060a6d7077696f0740df696f96f60c921ef60070e062f0270001ff060062f006d7aa70760db66ce4f6c6060f96f0e07fba7077e21ef60f80001ff666c6c00e66d70ee621ef660762ff6f662f6dadb6ce4f6c60f60f00eb13031ef1c2f1c2f13031ef2b0e2fe6df23031ef2a3f2b1e2fe6df223031ef2c2f0e21191f12f13031ef15c0df2b950df1262f0e2550001ff112b160f60f0e260f22e52df591df2b11 135))) (by decide +kernel)
def ZfC : List Zl := Zo Zi 256 10 (unB 60 0xc08144404102dc0820144404102d00c08201804102dc7c08141804102dc3008141804102dc2808141804102dc0820141804102dc0814601804102dc0814341804102dc081418b804102dc081418045c102dc08141804a0102dc08141805dc102dc0820141c0411d9c0820141c0410d9 15)
def ZmQ : List Nat := [1397,8188032,15131201,15155393,2356,3023,1369,3819,906,908,1072,2344,1804,3047,2,902]
set_option maxHeartbeats 0 in
lemma ZmR : Zg Zh ZfC := capStepP ZmQ (by decide +kernel) ZM (Zn 115 498 0 (Zb Zm 1040 (unW 0x130e031e00b032021233f21b05cf3a80001ff01b01b0601b060090001ff01b25cf31e09c009c03ec201331100760001ff13010031e0c1f133f032026cf233f21b013a80001ff01b01b1b005cf1331b0601b0600a0001ff01b2130e0338bf10e09c009c03ec23131157f311af8bf32460001ff233f21b3c1f3a80001ffc1f1b31b1c1f31bc1fc1f30a0001ffc1f1b2c1f0e3c1f3ecf139cc1f3ec200dc11e010066f5b21efdf21ef2e0140020e011e01b0101b1b000b2e01b01b004f004f01b2e01b011e010f2e004f09c009c00ec0e0dc10054f9e011f0e0a40021e0770001ff00f60001ff001b0d40df01b1b000b0e0b90001ff0e01b01b0e01b011f011f0e01b0d40df1e010f4e09c011f09c00ec0e030f130f00fb5e0fb7e0cd81f2d3f1721ef22b3f020021b0b30df010f0e01b1b1e0fb1bfb01b0e01b2e06d1b6d2b30df1e010f0e0fb0e09c009c06d0ec2013311003b1331010160001ff030e03200e233f21b01358f01b01b1b000b1331b1b10c1f6301b060790001ff01b2130e03310f100309c9c1009c03ec20fb00e5f066f5b21efdf21ef056f356f9e0a1fb00a3f00b3f020e01b0a091f091f01b0e1f1be1f0e010f0e01b1b001b2e01b0a0e091f00e1f9ce1f3e09c00ec00a4f30e0331a4f003bc60001ffc1f133f33f00f0edf30270001ff00a5f3200233f33f0208f0ec21ef21b061f3d60001ff01b01b0601b1b000b61f33b5f1bb5f060b90001ff1a0001ff001b261f31e09c03310fc8f0e0b5f9cb5f03ecec020fb6e059f359f0e0a700a60001ff1e03af0970001ff0201b0a0e01b01b0e01b0e010f0e01b1b1e01b0a2e09c009c3e0ec00790e090e09af22d3f1721ef4e2e0f3e0f0e2670001ff11e2090001ffc60001ff1e21b0a50df991f090001ff91f01b01b0a50df01b0a50df014f214f21b210f2021b1b22a50df90091f009c009c0214fec14f230e27e03e202230e200e200e21b0a0e01b01b0e01b0e0221b210f2021b1b22a2e09c009c02ec2029c9c224e011f0e04e208f0ec21ef230e21cf01e21b0a0e01b01b0e01b011f011f0221b210f2021b1b22a2e09c011f09c02ec2029c9c22013311003b13040030e0333b10e0c31df185f034047821ef030a031ef0bd39b0a031ef0a031efa031ef80bdbd33a031ef0bd0a031ef0bd09b0a031ef3d22df39b31e09c009c0bdec0a031ef001338b1003b3b304003e23b3b0e23b131df5e26cf1e21b0a0f362f0a0f0a0fa0f80fc21effc21ef6b3a0f062f0a0f262f2a0f22f5dffc21ef223301821ef006b3805621ef5621ef9b0011fe4f11f223225fec1b2 118))) (by decide +kernel)
def ZfD : List Zl := Zo Zi 256 10 (unB 68 0xc08141864042d0000c08141d28042d00c4c08141c045c2d00c4c08141c04a02d00c7c08201c04102d0000c08681c04102dc280820141c04102d00c0868141c04102d00c0838141c04102d00c083c141c04102dc08203c141c04102d00c0814781c04102dc082014601c04102dc083814601c04102d0000c0814c004102d 15)
def ZmS : List Nat := [1397,15131201,8188032,15155393,2161,906,2153,3023,1674,1072,902,908,1048,2356,3047,262]
set_option maxHeartbeats 0 in
lemma ZmT : Zg Zh ZfD := capStepP ZmS (by decide +kernel) ZM (Zn 115 498 0 (Zb Zm 1034 (unW 0xdc0b0e00b07c001b0dc10f10f01b01b0601b011f611f00b14f2014f23b660001ff2b90001ff3b2c10df0b1e062f0062f025fec1b20b0bec2098fcc600e5f060e086f0601b660ab01b01b011f611f094b04b3b60606b61b0710df2e862f62f0e862f81b862f62f1b88ec81b03b744074901b070400401b040adbdf0e0360001ff09af4414f14f401b48a6df1721ef40404cb0e0f3e0f0e41dc90001ff44000b344007401b040e062f0062f0425f25f14f06b4801b046f98f0e098f0e01b0e5fe5f00eaf1e01b0e0adbdf0086f0e044001b08cf006cf0e030e088001b01b0eaf0eaf4e0710df001b2e062f0062f0025f06b062f62f80044f0fdf0418f1102424066f5b21ef144001d4407c007cf410440ccddf46cf407c4401b0141b04005fdf405fdf01b0eb6df1beb6df0141b040401b4140040005fdf04eb6df4eb6df009c049f21ef040e1472e2950001ff6e21b4950df19b0001ff41b41b4950df11b2e21b2950df10e41960001ff429c229f21ef2030f130f70fdf970e015f03b03b036f06cf6cf00fb2267f2002a3f026d0e26cf21b330df9b001b1b08cf08cf0e1b0330df330df01b01b226d1b6d330df09b008cf1e09c9c6dec0130e10071e1040703e221f11e2750001ff1de21b0110a0001ff01b01b1b806b16b11b1b40950df1101b2e21b2110e06b18180109c9c4029c22ec2073a172077a05b21ef0021af0040e0240e0470001ff0a6d4074260001ff07401b015f73b01b08e80001ff801b1b6b71b0601b0607a0001ff06d1b6d415f70e06b788bf8009c009c06d4ec0011e0f3e0f70e1066f5b21ef10027210040e0240e0470001ff074ecf0415f72410401b071701b087801b1b6b11b0701b070290001ff01b4710e06b18009c009c04ec01e101e0f3e0f11412120436f10204af1250dfa3f660001ff26cf1b13b0e1b07119b1af01b1b31b11b11a0001ff1b11c8f10309c9cec0e0e5f05b21ef0030e024e086f0e020e0a4006cf0015f020e01b0a0e01b01b0e5f0e5f080801b1b6b01b2e01b0a1e0e5f09c06b09c9c8009c00ec0fb11fb0fb0fe6df0df21ef56f356f2e0270001ff0020fb6cf860001ff21b100e1b07101b09b001b1b01b001b11e09c009cecfb71fb0fb066f5b21efdf21ef0056f756f3e06dfb0e01b701b0e01b1b01b0b90001ff001b1b01b006d1b6d71e09c009c6dec0110e0407c007cf00b0a404f41df10401b0b60df1ab01b01b0601b060ab01b4b60df11e09c009c04ec0 112))) (by decide +kernel)
def ZfE : List Zl := Zo Zi 256 10 (unB 60 0xc083c141c048a0000c081444048a0000c082018048a0000c08681c067600c0814341804d200c0820141c04cd00c7c08141c06310007408141c042dc4c0820141c042d00c0816981c042dc4c0814601c042dc099414601c042d00c4c081418042dc0820141c64042dc0814601c64042d 15)
def ZmU : List Nat := [1397,906,3833,2421,1691,3023,11723329,8,3961,908,3819,3994368,3047,1072,5058688,2924]
set_option maxHeartbeats 0 in
lemma ZmV : Zg Zh ZfE := capStepP ZmU (by decide +kernel) ZM (Zn 115 498 0 (Zb Zm 800 (unW 0xecece60001ff7711e0f3e0f71e166f71154b74b17551570f5357512b5713af7515f74b51cb2b5711771776b1162f15171ecec070001ff5cf3fb13104f12b3167f3b90f10b2b34b981df4b1cb4babf4b335cf3162f35cf35cf3080df2becececfc1f3fb1cc3104f12b317c1d01f34b781df4babf4b33c1f3c1f3c1f35c0df2bececdf0001ff950df9fe6df1cc1104f171e4b86f4b2b2e4b5d4bcb0e4b11711e4b3b100001ffececd6f61f3fb5cc390f04f55331a4f1d557f5c1f1abf50b5f0edf390f7c01f7c55a5f34b21f46f4babf590f4b08f90f4b4b3361f361f562f3b5f5361f61f33fb1338b12b13b2b35d12b12b0e3abf333b2babf2b357f2babf2b34bb3f4bf2f6b21ef4b4b34b0e30ebd5d3bd0e3bd308b8bab10d5f118f104f066f5b21efdf21ef040303bab960df07c007cf004f2b04f077f4ab0cbcbf6f407c42b1cbcb04f04010ab0d5f0004f0eb6df0e0408bfb0e8b04fabb3f0b8b0be20df0b1afe20df8b8bab560001ffd90001ffcb360001ff0be20df8b88fb4e825f80b3f19b9b0113371803b9b3b9b00712f35d005d5d6040030060e0333b3b0e021f270001ff720df0349b09b04f2f6b21ef6cf030bd3003006b389b805d1e0325f00fb7cc605b21ef006606b0060e086f060060a7075d6cb058f6060420df88fb7e825f80970001ff70e073e0ea6df5b21ef9031ef056f356f6e091f5e0740e08cf0e0cb036f2e075e06b081e025f00fb0070e0fb0e066f5b21efdf21ef1e056f756f3e0fb8e074fb3e0cb036f2e0700fb4e081e025f0001fdc10f10f0dcdccc0b0e1f06004f000b0060e80001ff000bdc10f010f0ecf21f3bcb01d0c10df0b000b0e0e1f0e00b25f00fb1338b1003b3b35d04003e23b3b0e23b1d22019b9b07c0806bbd6bbd04af69b0211f211f4e2ccddf0d21efcf21ef1e2bd30fb006b389b805d0022ec232ec20fb0e066f5b21efdf21ef056f356f3e0fb1e021e070e070f1e08081e011f011f0a14f4fb014f0014f0161df014f14f20ca3df00a00fb1e06b080e0ec0e0ec0 93))) (by decide +kernel)
def ZfF : List Zl := Zo Zi 256 10 (unB 60 0xc4c081418045c12c08f81418045c12c0814c818045c12c0814f418045c12c08141954045c120ac08141c04a01207408141c04a012c099c141c04a012c0880141804a012c0880141805dc12c0820141c0454110000c0814c0063e00c08141c059a3e00c300814180532c280820141c048a 15)
def ZmW : List Nat := [1821,2893,1816,2407,5058688,8,1804,3051,3283,1171,908,1154,7721472,7190032,1113,2924]
set_option maxHeartbeats 0 in
lemma ZmX : Zg Zh ZfF := capStepP ZmW (by decide +kernel) ZM (Zn 115 498 0 (Zb Zm 804 (unW 0xe30001ff00c20001ff7091f7cc0e091f0e3fe3f0091f028a6df00434230001ff040b32df0400bc279df1e07f0df01b070f0bc7bc070f070fecadfe1fe1f70f70fd3f0e0cbcb24340e020210403b040bc91fda2df008afa0f8af8af001b070f0d6adf9070f54f054f0070f20bcd3f0092fa5fa5f92f23bc1bc1070eb07202932df070bc91f1e0200001ff01b070fcc70f0bc7bc070f070f02074f70fd3f0040cbcb26c34aa1df041e0202432df040bc91f00f5df00a0f40adf40adf001b070f0cccc56f70ff06df90e3fe3f70f54f054f0bcd3f0092fe3fa5fa5f92f23bc1bc1070ecf0701e0001ff07202bc91f2e01b0f011ef0018f5e086f0e0d9f4481f00f2f0400cb053f98f53f0e0d5f0d5f5e0bc0eaf4e0cb0a0fa0f1e0651df091f00ecadf5e086f0e04cb481f00f2f0400cb053f98f53f0e0d5f0d5f6e0bc091f0a0f3e0cb0a0fa0f80e01b0f7f056f56f056f0cc018f18f018f18f0056f67f2086f053fcb81f9d9fd9f92ccddf09cb53f353f057f0e01e0001ff230df02023e0e1fcba0fa0f001b0f7f00cc02b10e0a6fa6f0053fcb81fd9fd9f31f2f2f01053f353f0d5f0d5f08b0001ff102025e0cba0fa0f001b0f7f00cc0d40001ffe8f006c06ca6fa6f0053fcb81fd9fd9f31f26d6d31f08f031f53f353f0c5f0e0bb0001ffe8f02023e06ccba0fa0f0070f0133bc1bc10070f3b70f135f35d0405d030e0333b1005d0b90001ff185f0a5f346d04f2f7c21ef7821ef036d0309b9b70f003344f05d0e4f00e511ef039b0bcbdbc35dadf9b91f0bd089b80bdbd3344f9b44f05dbd5d09b0bd0e511ef9be511ef0bd33bab70f01cc10e040e07cf00b077f481f042b10400bc1eaf3e081f04a3f470f04cc10070f0400d5f086f02b04cb4d3f0d5f042b14404cb030e4d5f0d5f0442b14400340e0bc4eaf5e04006b4960001ff0e0dc10054f00cc6e0a6f0069f0e077f40001f081f81f0e001f00191df0e0bc3e074f0081f00180df3ce60001ff330df3170fdf9bc7bc10115f3b3c03b73c35f0e5d13b1d90ffe6df4d5f5d36c6c4b67f4b1d3c05d781df3c4bd111ef6d0e4bf2f04b4b6dbc330df38cf44f5de511ef6d 98))) (by decide +kernel)
def ZfG : List Zl := Zo Zi 256 10 (unB 64 0xc0814c00598120c30081418049c12000c280814185c1200ac08141c045c12007408141c045c12bc0814c81c045c12000c081640045c12000c0814c0045c12000c08169c045c12980c081418045c12bc0c081418045c12fc0c081418045c12a80c081418045c120c7c081418045c120c30081418045c12 15)
def ZmY : List Nat := [1821,4063,1816,1048,327,7190032,1804,2988,1171,1072,3051,2153,7721472,2161,2924,5058688]
set_option maxHeartbeats 0 in
lemma ZmZ : Zg Zh ZfG := capStepP ZmY (by decide +kernel) ZM (Zn 115 498 0 (Zb Zm 697 (unW 0x1b4030f410e040e07cf0209af44d3f0d5f042b1440440a0e4d5f0d5f0442b14400440e044e0cb400441b0001f01f054f30f020a6f69f009af3e001f04130001ff04a41e0230001ff040c32df0400f81df0e074fcb001721ef1721ef030f0e0d3fd3f30f4e0d3f1e06c0e0d3f0d9f281f26d6d2281f2152df02281f21e08a6df0d3f2e081f26d21b454f030f418f500e5fe5f704004086f03c0001ff044d3f0405d404cb070e42b14400c50df0e40e04400e1f2e040044f30001ff4030f470e040e086f0991df08cadf44d3f0405d404cb00b0e4070001ff144000b344004040a0f3e048034b031efb031ef790999dfb06df54f30f997df0b06dfd6adf0d6adf56fe0fd3f00b06df999df30fcbe0f3e0f904fdf004fdfb06df0b06df030f030f309055feaadfb06df0e01b9030f990e090e019bdf02099d3f09035f909039192b1990033990e094e0900391b4030f450e040e07cf02044d3f04044040a0e42b14400f40df0e40e044e0400441b4030f490e040e02b3df02044d3f04044f404cb030e42b14400220df0e40e044e0480341b0199df900e5fe5f054f0e3fe3f054f020e0434eb0403b0400a0fa0f070f001b90bb9530fd6adf90556f9230fd3f099339292330f130f11901d590099cc031b90bb9530f920f06df90a6f9230fd3f0996c339292330f130feb190f32df590099f0edf03570df01b0e030f0055f0055f0cbcb255fd3f0040e0202355f455f1040e32df0405d6df96e01b00b91df7054f30f566f1e020e04a41040d32df0400a50df0e0eb6df001b00c20001ff7054f30f020a6f69f0e020e044a4230001ff040c32df0400a50df0e074f00 76))) (by decide +kernel)
def ZfH : List Zl := Zo Zi 256 10 (unB 68 0xc08203c141c6404120000c08144464041200c082014446404120000c08201864041200c0820141864041200c0814341864041200c0820141d7404120000c0814197404120000c08201d2804120000c0814c005141200c3008141805141200c0814601805141200c081418b805141200cac08141c059812000ac08141c059812 15)
def Zna : List Nat := [911,1397,2986,1804,8,7190032,3819,1816,3023,1171,2,2096,3833,7721472,5058688,1113]
set_option maxHeartbeats 0 in
lemma Znb : Zg Zh ZfH := capStepP Zna (by decide +kernel) ZM (Zn 115 498 0 (Zb Zm 822 (unW 0xd80df60f650001ffc30001ff0e0f425d01dbc91f07095dde0001ff2ccddf72f5df650001ff0e51df0e0cc5e05d0e200bc1bcae0214f2214f25d214f202200bc2e06c007a2df0e2c80df1650001ff0d51df0310035f5d05d5d0e20bc1bc2e06605d05d61e022ccddf2200bc05cf1044f5d6c2f5df223ba80df650001fffd930001ffc1f01cc3103b30e030bc1bc1fd02a1df010c1f9fd0603e2010df22fd0bc30e0c1f36c002f5df0e2980df1650001ff07d0001ff0310031e0bc1bc2e066010061e022e5fdf2200bc00b10e06c2f5df223b350001ff650001ff0a51df0cc31001e2e3f00bcabc4e066006003202010df02208f220bc00b61f0b5f2f5df22880df560f60f1b0990035f5d05dbc1e05dacf0e010e09904005d05d74f274f071f071fccddf0071f071f71f21dddfbc0899044f5d6c201dddf1dddf71f60f60f1b0e0cc7e012e074f074f0e0940e02a1df0071f1e0201dddf0bc3e06c0021e01dddf03b680df830001ff9b01cc1104f0030001ff6bc0e086f66035f65d0405d05d0604bf2f4b04b4b6605d9bf2ff2f209b0bc9b00804b9b6c0044f05d002f5df4bf2f9b1b4430f4cccc30f110e4bc0e47cf424116df14481f4471f71f0e471f4400e42b14400e4041dddf4bc2e46c4414f425f4ab400e41b4311454f30fcccc30f42aa6fa6f30f69f4a116dfa471f71f4281f81f471f71f471f71f40042420044d20001ff540af0001ff5401dddfbc4143474f14f25f04041b1fbfb30fcccc30f66f4159f359f130fa27116df1a81f81ffb71f71f16d6ddb271f70fdf070fdf12b110aa0001ff71202501dddfbc91fe1f8af8af436c14f25f01011b7fbfb30fcccc30f30fe3f69f4a59f359f1116df7a81f71f71fdb71f6cd6f7db205ecf5705e3f0e3f4b1df772021dddfbc6c25f25f4314f25f07071b4040418f18f1018f18f101402086f19af9af44eb1420114b63df77f11e477f14242041140401dddf1dddf041dddf1dddf046c14f25f025f25f41b40418f1002b04bc0e086f02b0eb440042b1440b63df40eb0e400442b1440044001dddf0bc41e06c0014f025f40025f25f44 97))) (by decide +kernel)
def ZfI : List Zl := Zo Zi 256 10 (unB 60 0xc0815bc180412c081434dc18041200c08144818041200c08145818041200c081494180412c0814349418041200c0820f4180412c082014f4180412c081434f418041200c0815f418041200c08201954041200c300814b8041200c082018b80412c0838141c640412c083c141c640412 15)
def Znc : List Nat := [1072,1951,2096,3023,2088,2988,7190032,906,3819,2924,1369,3833,2921,7721472,1804,5058688]
set_option maxHeartbeats 0 in
lemma Znd : Zg Zh ZfI := capStepP Znc (by decide +kernel) ZM (Zn 115 498 0 (Zb Zm 850 (unW 0x1bdc0130e0231100bbecf22acf600f0edf3011f002611f11f003110092fab1df600611f011f0030e062f0e025f25f33b5f062f0e033bdcf1ba4f559b1df35e8f711050dfa0522a4f0f0edff0edf5342dff0edff0edf208b1df71fe8f050dfa671f71f208fa92f55f62fa1a4f303b5f62fa3b160001ff1bd00001ff0550e03516b1df00bb53e2f32df58a1df0c32df0bb02cb2d3f02e2cb0e2cbcb1e2cbcb22002f91f0e062f0e00bf71df302f432df062f62f02f014f223b560001ff1bf00001ff0fbbb60e03a1a3f20bbbb225b1df6006069f632df6002600aa0a1dfdb00bbdbd42df64f0001ff600660e0a0e062f0e0390f062f0e090fdb60f60f1b110001ff0bb5501d00e0f3e0f71522bb5005069fbb3b002bb250047fcb7d3f0ac05250df5cb06bb6bb255cb00791f0e062f0e035062f014f07640001ff560f60f1b110001ff0e57fa1df05250df550e0f3e0f52250f0edfa60001ff55252071fb42df0ba0001ff50656208f0db91f62f0181df5703b5f62f03b290df600001fffd1bc1f0131053011fd09a1df0102531074f00371f404fd0f2ff2f2484edf50030e0c1f38e5df63003190df19a0001ff01b0310031e012e0220100220074f71ff2f0e06d6d2b5f00b1006000f5df00850001ff5400001ff01b03100c1f0500a0e020e0220b5f00b5f71f050020208f1e00b500f5df0e060f60f1b00fb0e0d5f0055f055f014e074f74f0e074f74f1e0acb4fb009a1df0cb0e0202fe0090df11b1011e0f3101706df36311f0054f4c0001ff54f060e0f371f1092f611f0490001ff62055f030e0131062f01030034b21ef4b21ef0e069f0bb3e069f0e0a6fa6f59f011f0acb40cb0e069f06a1df0cb0a90001ff0632df011f3e069f1e062f074f011f0e03be80df1bb10001ff0fb55a3f056069f6a1df6059f359f660a71fdb0560d42df6fa0001ff6200a0e0681df90f062f0fd0300db3b910001ff650001ff0ba0001ff0fb3120e5f05d5d2011f11f67f2086f007008086b66be1f0e1f0011f011f405d0e0a0f86b15f6be1f62f62fef8df4060f60f650001ff0061df01e0f3e0f1e5f66f00242011f11f99bdf11f11f2086f00191f091f0808950e1f0e1f0011f011f14f014f014f14f25d14fca3df091fa0f8a0fa0f6be1f62f62f7a2df40 104))) (by decide +kernel)
def ZdS : List Zl := Zo Zi 256 10 (unB 66 0x980c0814341804122f0302050d060104a2c0c0814341804123f0302050d06010486c0c0814341804122a0302050d06010480c7c081434180412034e02050d06010480c30081434180412030a02050d06010480c4c081434180412030220050d06010480c08f81434180412030205a00d0601048000c081694180412 15)
def ZjB : List Nat := [2924,3819,3023,8,1427,908,7190032,1076,1804,2986,2153,2096,7721472,5058688,1369,2988]
set_option maxHeartbeats 0 in
lemma ZjC : Zg Zh ZdS := capStepP ZjB (by decide +kernel) ZM (Zn 115 498 0 (Zb Zm 725 (unW 0x90001ffe01df1b0f7f30e056f0e03b0d1fe0f3e0f30030300e3fe3f059fe3f54f054f02e0f03008f0e0a0fa0f055f0330b5f0d11df51b30fbfb556fd6adf3050e32323135050e30e3fe3f56f5323230f03008f06033cc00e3b5f0470df3c11df51b3012f35e0f32e0f9b1df30e51e3e3fe3fe0f530f53508f59061f4e3b5f33b51b30fbfb559f3200e32323dc35050e30f06df305323230f03008f0603300e3b5f0f6fd01df1b305e0f30e0f0e36363dc3850001ff810001ff47f1e23630e3fe3fe0f970001ff116df22f42df2208f22025f25f3e3b5f3670df0f6f8bf1b0e055f0055f0e010a4f355f355f0030300e3fe3f0e3fe3f55f00255f03008f005d6df31e0330b5f1e0711df51b00290001ffa4f0566f00510e020200b1df051050e3f0020205008f0e061f0004f0150b5f0611df51b00290001ffa4f002fb5e8fca0001ff05040df050e3f005008f0e061f0e0ee0001ff50b5f0511df51b00290001ffa4f054f0205e8f0e02020ea1df05f40df0505060e02020e052e061f1e0d40df51e0a80001ffa01df1b0030fa4f30ffb00fbcde8f0e060603b0ca1df1e2e3f0600d6f00f42df1e2e30df02e200fb0b30dffe0001ff0b5f02a80001ff720001ff420001ff001afa0a0091f310e03b01b1df091f091fc1f0720df0e3fb5fb5f00942df2e02091f720df008f0e08e6df008af00b61f025f25fb5f025f111df51ba4ff7f300fb560001ff55031150bb55810001ff551151150e3fe3f05fb970001ff55030ffb0fbe42df5fb1df25008f031fa4fa162df5030153b5f0860001ff0590001ff51b00a00312e02021050e3f0e02025008f00a0f8afda2df0e0150b5f8afa0fa0f0c60001ff0f01df51b00a0e023a00fd050e3f005008f0061f50b5f01bdc313115331105bb53e2311442df552281f1e2cb0e2cbcb0e2cbcb2233a3130533b5f5314f22 85))) (by decide +kernel)
def ZdT : List Zl := Zo Zi 256 10 (unB 60 0xc09c01418041200c090814180412098088014180412c30088014180412c28088014180412c30082014180412c28082014180412c4c08201418041200c09b41418041200c08381418041200c083c1418041200c0aa01418041200c0820c818041200c7c086018041200c082060180412 15)
def ZjD : List Nat := [1821,3023,3833,906,8,7190032,3961,908,1076,2924,1414,1427,7721472,1369,2165,5058688]
set_option maxHeartbeats 0 in
lemma ZjE : Zg Zh ZdT := capStepP ZjD (by decide +kernel) ZM (Zn 115 498 0 (Zb Zm 789 (unW 0x1b0bf7f359f0559f359f315cc300d5f00dcbb1500300770001ff00dc500330f0b0bb5160001ffbb25890001ff5cb05000b30b1e0332e031b0b199df3e0f37c5e0f2e0f315cc3e0f0b7c5a52bbb15053e0f0b7c5a5190001ff505330f0b850001ffbb7c5dcbb253b5cba5a30b30b0b7c300b3353530b3ff21efff21ef0e0f09df0f7f004fdfdc56f2e0199df0f7f059f0e030f0f7f0199df0e0fdc4c60001ff0cb1e0a0fa0f002cddf0f7f05d6df055f5e01b00110199df00cc0e07c04b0001ff50011f11f0bb0e011f11f030f0cbcb31f07cf40001ff45cb50010e07c1e011f1b0030f130ff7f00cc0e0d5f2b0001ffe8f1e06c6c1e081f81f30fd3f031f060001ff81f81f22f1df81f6e06d890df51b0011054f7c5e8f0e02027c07c7c1df05501002027c07c60011f69f0e020207cf2f005010e07c0d40df50e011f790df3c1b0030f130f70fdf3ce8f0e060606c1df03c3c0100600fe6df0d5f006c6c006d0e2f2f220e08cf0b30df3c0e06d690df1b10001ff001101310e08c1df018cf08cf03010060005fdf0eaf2e028cff2f0e08e6df0e00b10e01bdc01231100bbeb330d5f002eb2600307c002611f11f003110a5f92feb600a5f60031e0332e0a5f33bc00001ff1b641df0bb3a1d50001ff202bbbcc6066f3bd5f002acf260060600266c6c00a6ddb0bbdbbe1df6006600a1e0390fe1f2e06ddb60f60f1b541df011e0f3e0f711cc1066f2b10022b2100503b00250047f16c1df056bb252b1cb05001070f0e031e1f2e0160f60f1b070f0055f055f010cc00fe0a4070f0e0202b0cbde08af0a0f00590df11b1011d6adf3e0f3101f0fdfebf011ef0606307c002060e0f31092feb6206055f030e0131031e035b21ef5b21efcc0e0f0fdf066f004fdf77f56f3e066f1e0a400cb0fe6df066f0ce1df3e0e1f0e0ea6df066f0004f2e0490df2b1b441df01cc1100504fdf356f660606002060a105be1df620600100e1f02b1fd031e01 89))) (by decide +kernel)
def ZdU : List Zl := Zo Zi 256 10 (unB 64 0xdf80814180412000dc408141804120c3084081418041200308408141804120000840814180412bc0c280814180412fc0c2808141804126c0c280814180412000ea40814180412000c7008141804120c28f00814180412000de00814180412000d9008141804120000740814180412000c099c14180412 15)
def ZjF : List Nat := [1821,3833,2088,3896,7190032,2893,1369,3803,1674,2,1427,906,2924,7721472,5058688,3555]
set_option maxHeartbeats 0 in
lemma ZjG : Zg Zh ZdU := capStepP ZjF (by decide +kernel) ZM (Zn 115 498 0 (Zb Zm 692 (unW 0x1b0e0dc10054f0199df10e0bc2e054f0e059f3e054f0e0abc40020e054f0f90001ff0071f0e0bc0e0a0fa0f1e054f0e074f1e01bdc35dc1dc154f54f59f017c7c000b5100dcdc11200fb05d99df1007c0bb053fa1260001ff5263f07c5630001ff1071f71f0c0001ff500dc10031a1e074f0e011b1e054f54f07c7c054f54f07c7c2e0da0001ffe8f007c0011f11f0011f11f069f00db0001ff40f30001ff260001ff407c630001ff71f71f0c0001ff0e012e07c74f1b054f07c2e0ae0001ff0bc07c1e011f069f2e0340001ff0e50001ff4007c0630001ff0071f71f542df1e0dc1e0bc0e07c0e074f1e01bdc54f01dc1bc00fb0dc07c00dc107c020001ffab0001ff1071f960001ff00bc1dc1e074f0e011b1e01d3c0010fbfb0d6adf0012e06c6c003c81f81f281fd3f093c81f3e0ecadf6c6d1b1e0c50001ffe8f053f053f10059f020e0f06df0e06c6c006ccd81f81f253f81fd3f097a0001ff81ff0edf0f0edf2e06c6d1bcd030dcdc3b3dc1b3f0c60001ffcdbb53f3c0e0f1acd11f11f053fa3f6c6ca310001ff517df3e2d9fdf0001ff0530dfcda36cd9f1b0e0100100bc2e0f011ef8e09e271f220bc3e070fdf0e06c00221bdc2dc11dc12f40001ff7c7c0bbb1e0f12beb0001ff110660001ff1bbdc1dafda0001ff11f11f0450001ff7c3bbbdc11a50001ff7cbb7c31fa20001ff1d9f31fe42dfa30001ff31f1dc10dc31dc0e16cdc1dcd9f11b2e021e04b0001ffe8f1e06c6c1e001f81fb50001ff81f81f2d3f031fca0001ff81f5e06c6d1b0e010f011ef0e0bc9e06c6c2e09e20220bc2e0eaf1e06c00221b0e010e07e0001ff00bc7e011f0e06c6c1e06c6c00ae208f00e20bc8e06c0022b40001ff10f01ecadf1bc0e0a07c00a107c320001ff8b0001ff1071f070001ff010f0bc10a0f0e06c0e011b0b30fb133113e5fe5f0066f2b10fb0dc2b110030670001ff0fb0560df50031fb0bb58d1dfbb252b1071f5000b30b0fb0e033e1f006c0e03 90))) (by decide +kernel)
def ZdV : List Zl := Zo Zi 256 10 (unB 64 0xc4c0820180412000c08802018041200000c096c180412000c0820a418041200000c0868180412000c08203c180412000c30281418041200000d9014180412000c304c14180412000ea808141804120000ac0814180412000d380814180412bc0c300814180412fc0c3008141804126c0c300814180412 15)
def ZjH : List Nat := [1821,3833,3933,8,1804,7190032,1816,908,3819,1427,3051,1369,3023,1076,2924,7721472]
set_option maxHeartbeats 0 in
lemma ZjI : Zg Zh ZdV := capStepP ZjH (by decide +kernel) ZM (Zn 115 498 0 (Zb Zm 712 (unW 0xb3fb90df661dfc1f30f6f1fd1011cc311012ffd091f460001ff30fd07e5df7e5df60102df0034fd024091f4720df0fd038e6dfc1f300c1f30e03e90df11b1f7f3670001ff3cc32e12b2e13115fb5a6fa6fdaf161330f1fbc8f5610001ff121531f3131131f0001ff0e13311313139c9c1bdc31cc311fb2b31cc0001ff5a1df3e2cb0e233dc313dc322a90df11b1311d6adf313170f1eb0e1eb31cc0001ff530001ff2161eb31fe1df92feb121050df92f55f33131131133131337f2b1b941dfeb1cc0e170f2beb13bbb3e2cb0e2113c0001ff112b1aa1df122990df2b60f60f1b841df70feb11cc1166f2b113eb11513b570f52565eb13bd6f70f558fa3f255db1191f3b70f1e1f12b1fd1c0001ff3151140001ff19c9c1b00fbfb0054f030f002020cc0e0fb1e0a6f0e069f0e0060001ff81f40d3f020030001ff081f058f0a42df2e0fb0fb3e074f0e06d09c9c1b741df030fcf0001ffcc600fb06c6006c02cb22cb0e2cb208f60e20a1e06c002cb29c9c561df00dc10054f1e060e0cc0e091f1e069f0e060e0a40cbcb91f1e0830001ff0cb0942df3e08e6df2e069f1e09c9c1b0e0dc10e0f09df100dcae0e3fe3f0054f00e0fa40020054f0eb0cb4e0a0fa0f0e0f011ef4e09c9c1bdc01dc100fb0dc0e0dc10950001ff2b1cb0260001ff0014e019c9c1b0e0dc11e0cc1e0200fb2e0290001ff400040df081f4e00b8e01e9c1b1e0560df50011003b5054fd6adf00100cccc00cccc0a6f56f69f005cbcb40cbcb905cbcbcc51e030e0ecadfcc74f9c9c1b1e0dc500dc100ecf5054fcccc00cc1e0d99df0069f005cbcb40cbcb905cb5a6f1e030e074fa6f9c9c1ba0303ba3b3dc1c8f54f54f0554f54fe0fcccc50cce0f12aa6fa6f50a6fe0f69faa116dfa4a3f9af9af2360001ff9af730001ff9afa5fa5f842df00ea377f3a74f9af 84))) (by decide +kernel)
def ZdW : List Zl := Zo Zi 256 10 (unB 60 0xc4c08201444041200c08a41444041200c083c1444041200c081620440412c082016204404120000c08177404120000c0868e804120000c0814e804120000cec081804120980c08201804120fc0c082018041206c0c08201804120a80c082018041200c30082018041200c280820180412 15)
def ZjJ : List Nat := [1821,3833,3933,1804,8,906,7190032,3961,908,3819,1076,2924,2982,1171,1369,3023]
set_option maxHeartbeats 0 in
lemma ZjK : Zg Zh ZdW := capStepP ZjJ (by decide +kernel) ZM (Zn 115 498 0 (Zb Zm 742 (unW 0x9a0df19c9cecec761df001101310e0e02df01091f091f5d44f44f0e091f00c401efc1f0e0291ff2f0e08e6df0e05cf1044f9c9cecec1b131101e1311fb12101eb31e8fa2101e1eb31e8f92f61211cb1050dfa55f3313013313131360f60f9c9cecec1be41df70f0113eb0e1066f2b1070f022b2100503b070f0250e02b0eb13b070f56b02df251cb0500191f070f0e031e1f2e019c9cb21df0ecec1b3e0fb0e010e0fb0fb0e022e06c1e0340e0cb0e0cbcb20b5f4e0cf7df00f5df0e0a0f008a0df19c9c3e0001ff0ecec1b031070f070f5d0fb010fb0fb0e0220022006cfd00f2f0e06d6d2b5f05cf1044fcf7df0f5df00a0f9c9cecec1bdc01300fb030e05e2cb0e2033e0227c0df2becec1bd41dfeb1cc0e170f2beb13bbb3e2cb0e2113b112b1802df1229c9cecec1bc41df01cc600fb060e07e2cb0e2013e0229c9cecec1bdccc1dc1dc11fb2bdc04fdf121fbbdc12b1cb2b0c0001ffbbca0001ff891df1dc0e1dc1dc1dc17a0dfebecec1b3f7f33f1df330eb3cc33070feb30603054f003023e0f33070f43030a0fa0f3003070f00330e036a0dfebecec1b0e3fbfbc5f0e3cccc3323cc3eb3170f5706df3635633f2ff2f20e39f1df936de3ecec5a0dfebecec1b0e38bf3e0f33cccc33eb3cc3eb3170feb3311f11f633e0f3ff1dfa116df1e2a5f2a5f22be32a5f2350001ff31d1ecec1b33010033013cc355f3070f13060355f0e03020e304305d6df0e3fd0e033030fd03b3fd90dfecec1bb41df3001f101f1af54f05cc558f102502c0001ff5511f069f720001ff601e0001ff4040df02c10001ff242f0001ff04f40df500820dffd0c1ff00001ff309f0001ff0e0881df820df011f004b3fc90dfecec1ba41df3030f130fb3f0fb21fcc3c12f103b21f03bd60001ff770001ff0040df06c6c60bf0001ff002f2f2e2e30df220530dffd0300fb00781df530df002f2f2 86))) (by decide +kernel)
def ZdX : List Zl := Zo Zi 256 10 (unB 60 0xcac0814c00412000ac0814c0041200c088014c0041200c081780c004120000c08177c04120980c08144404123780c081444041206c0c08144404120a80c081444041200d8c081444041200c28081444041200c4c081444041200c088014440412d8c082014440412c28082014440412 15)
def ZjL : List Nat := [2924,3896,1048,3833,7190032,1171,2893,1154,908,3283,3047,906,3884,7721472,5058688,3559]
set_option maxHeartbeats 0 in
lemma ZjM : Zg Zh ZdX := capStepP ZjL (by decide +kernel) ZM (Zn 115 498 0 (Zb Zm 751 (unW 0x1b10011001118f18f110018f18f110e0e5f04400441e07cf010eb144eb1440411cb040e0110011eaf00e1f006c0e041bab0118f100e5f040e07cf0dc0eb4042b1cb0400bc1eaf00e1f006c0e041b1f7f100cc100d5f0e5f018f18f11004007c0044007cf01053f1407c4612df14411cb04000e100ab10011e1f006c0e04cf0df41b404cc600e5f044bc1bc40070f470f47cf67cf600f0edf604007cf060a5f44cb7df0446cb7df08b7df0600bc491f00e1f1e0b60df0e4b5f00cb7df041bdc01cc600e5f060e018f020a10bb2b6cb0600bc191f00e1f006c0e011b0f7f31e0e5fe5f0056f5e0c301ef0e070f3e0203bc30e0cb2e0a0fa0f0e0bc2e06c1e01b3003b3c301ef00e3203c301ef0e0f06df30e06c003033cbcb2353f33093cb0f0edf30e0330331e06c0e031b3037c7cf02df3353f0e30353f331a3311f11f0353f33aa0e2116df1e29af229af2a5f220325f25f6e36c3329af2870df01b0afe020330e0cb0e05d6df35e06c3e01b0e0312df10e067f2e0e5fe5f21e011f0be6df3e0a400cbcb21e0cb0040df0e0bc0e05cf4e074f1e01b0e014e0e5fe5f00d5f3e06c6c1e01e281f2d3f1e281f20220bc6e06c0026d2861df0e057f10e012e0e5fe5f00eaf6e091f1e0340020091f00cb2e0bc08e6df0e08af00cf7dfcf7df6c0e025f01b1f7f300300d5f002b0e10030067f001d10e01053f3107c5f20001ff1211cb050013100362df10033006c0e03ba0df51b0011067f5bce8fbc0e02020d02df055d0202011fbe6df00040df0e0202f2f005bc010e0a81df505d74faa0df3c1b0013cbce8fbc0e06060c02df03c5d0600fe6df0d5f06c6c00e26d0e2f2f220bc0e0981df3c05d6c6d 78))) (by decide +kernel)
def ZdY : List Zl := Zo Zi 256 10 (unB 71 0x3021a32070104800004ce0a640e020900000c0820781c04120018501040f0380825b030a02051e070104800678040a3c0e0209000c088014781c04120018e0102aa03808240002b02051807010480003a040a300e020900000c28081640041200000018102f100824000000302083001048001c206040a60020900006c0c0814c00412 15)
def ZjN : List Nat := [1821,2986,3833,8,2893,5058688,3754,1816,1171,262,3803,1154,2924,7721472,7190032,2921]
set_option maxHeartbeats 0 in
lemma ZjO : Zg Zh ZdY := capStepP ZjN (by decide +kernel) ZM (Zn 115 498 0 (Zb Zm 719 (unW 0xc2f11b1bc0fe6dffe6df11b06df3e0f1bc104f070f140fe6df1fe6df0997df1bc07c0086f1102010e0f1bc107c95d1192f1209055f0bc191f00e1f0114011e01b031efb031ef999df999df0e0999df999df00bc3e0bc067f00997df0bc086f3e070e0f7bc55d6e055f0bc0e1f6e01dda0df6cf6cf03bccabcf12df0070fdb35f65d0205d06067f0086f6605d060a6d40ccddfccddf70f45d6ccddfccddf20ccddf600bca91f00e1f0c81df90f44f05d1e06d41dca0df6cf6cf0122dfccbc0e060db35f5d25d0067f86f05d06ddb045df2f020bc008cfe1fb81df44f5d6d1b03b3b4afcc490e0f517dfdbd9f1b1e0cc046f160df0e0cd900cdcd6e067f86f0e001fc5f4440df01f73e08cfe1f001b0f7f00cc066f0d5fecf230df0053f353f0d5f0d5f0490001ff230df2e067fa6fa6f0086f0e053f230df57f436f74e0e1f001b98f98f007c7cacce0f3b4d0001ff104f9147230df067f86fd20001ff4070df17c230df7ce60001ffd9f8bd9fd9f49101ef98f018cfe1fa0fa0f41d9f1b1e070bc066f0e072e067f0086f4e0740705d00a22df3e0bc1e0e1f7e0961df091f00ecadf0bc066f0e00b2e067f0086f4e074091f05d00922df4e0bc091f0a0f0e1f0084e01b0e010e0cc0bc004f04f1e004f5e0b001ef0019bdf020981f9d3f09035f081f09101ef0e0bc2e08cf00e1f2e06d01bab01cc6bc004f006067f005d020acb40cbcb7c45d6cb071f600bc191f00e1f2e0cb4c2f2b1bf41df41cc1bc104f470f2b467c467cf426eb71f4471f71f7c471f464bc191f44e1f42b146471f41b40044997df047cf7cf6600cc6997df004f00f06df600a6fa6f7c007cf0301e453f4407c446071f60e0440997df491f00e1f2e041ba047c7cbba453f1cccc110acc1e0f104f4a440a53f417c447cf42a116df10e49af9af7c4eb19af4a5f4404114a191f44e1f410e49af4 86))) (by decide +kernel)
def ZdZ : List Zl := Zo Zi 256 10 (unB 68 0xc0a88141c041200c083910141c04120000c08b4141c041200c0820b4141c04120000c283c141c041200c28203c141c0412c2808203c141c0412c4c08203c141c0412c0978203c141c0412c0820383c141c041200c09b690141c041200c0838f8141c041200c083994141c0412000088016b01c04120000c0822ac1c0412 15)
def ZjP : List Nat := [2986,1072,1821,3833,2356,4063,902,5058688,3819,1816,73,2924,3994368,2893,1171,908]
set_option maxHeartbeats 0 in
lemma ZjQ : Zg Zh ZdZ := capStepP ZjP (by decide +kernel) ZM (Zn 115 498 0 (Zb Zm 671 (unW 0xecec1b74fb137112477cc1144735f35f2107414424e3fe3f074ac1df770e467241cb1e4144846b1416c1e43b9d0dfecec1b7fb3b7ed0001ff7107cc71a35f35fdb076c6c740320001ff240001ff6d766d6d4a771462df7076c6d800001ff7ecec620001ff9b01137116b077cc1040044f44f29b8040e0240e0e5f8c1dfe5f074049b9b89b9bcbcbe5f0409b09b070806b76b9b44f006c0e09b040001ff13b700001ffececd61df9b0e107310135f444f44f2045a0001ff10209e1df1a20df9b2f2f049b10719b031344f6cab21efab21efecec1bb00001ff0177fb7cc3c0100dbdbfb04006c6c70f067f4006c1df0dbd3f4dbd3fd3f24dbd3f0b67df400791f0e0fb7006c0e0d3f4ab21efab21ef4b0df3cecec1b051df13c7101dbfb35f1dbdbfb6c6c70f45a0001ff3c067fad0001ff3cdb6d252f2f04591f0d81df3c7fb44f6c6d9b21ef3b0dfec1b070db426c06e1df52f2f79b21ef2b0dfec700001ff107044f4405e1dff2f5dadf73e40001ff1b0dfec700001ff91f007444f404e1dff2f71850001ff8d0dfec1b3cdb3cdbdb8a0001ff6ce30001ff5f2f71eec1b77c7c53f77eb0eb3135f04f04f7c5092f71070f50a6fa6f30eb7522dfa5f6a5fa5f90a5f91f07036ca5f3bd50001ff4a0001ff0ecec1b0fb310e0700808dbdb0ecadf044f44f0e06c6c006002b3df06d00db0444f0086bda2df006c8afa0f6d3ba50001ff010001ff0ececa61df0fb710e0700808770cc3e06c6c1e06d007041e0877006c8af8af6dececff21efff21ef66f0f09df0fb0700f09df0f09df0fb070067f0fb0a6f3e0e3fe3f00fb0199df0740cb053f1e02cddf0fb6e06c1e0c2febecec1b30fbfb53f1e304f0eb35f3040030e086f3600303f2f30a5f93f2ff2f20a5f30030e0e5f3e5f344f006c0e0f2f3 82))) (by decide +kernel)
def Zea : List Zl := Zo Zi 256 10 (unB 68 0xc4c0868141c04120000c0b8c141c04120000c0a24141c04120980c0838141c04121840c0838141c04120bc0c0838141c04121d40c0838141c041206c0c0838141c04120a80c0838141c041200c7c0838141c041200c280838141c041200c4c0838141c041200c09d038141c041200c082038141c0412c28082038141c0412 15)
def ZjR : List Nat := [2986,3803,1821,3833,8,2421,3754,7190032,3047,1332,2921,1171,2924,1816,7721472,5058688]
set_option maxHeartbeats 0 in
lemma ZjS : Zg Zh Zea := capStepP ZjR (by decide +kernel) ZM (Zn 115 498 0 (Zb Zm 717 (unW 0x8c0df1500001ff0011030f130f31880701eaf0eaf01040070005fdf0eaf02091f2e0de1df00cb0cbcb2eafcb0cbcb04cbcb0b63df00f8df0086b16b00cb1b707c7c772917007799004f0027270090e0290086f0eb09cb90cb937cbcb295d92fcb0b63df900900806b9e1f2e0cb93bac0dfef0001ff9b0fbfb30f73a1700776040029b8060e020e60e060a6d40749b006609b09b0a0f0806b15f6b9b2e06d9bf6f3f0001ff1b0f7f71e0707315e0e3fe3f2e07046d1e0a0fa0f0e06d100001ffaf6f5e0df1ba0bba7fbfb53f3b7722df97a0e0f47f3a46a053f3aa6d6d59f7a7015fa7aa36df6f470001ff1ba0fbfb7fbfb30f33adbadb330f130f01b06df603c3cccc00e6030f30cc6ccadba46d6d30f5cc0cc607a03cc6df6f470001ff1b70fbfb7fbfb733a0e73717076007306e3fe3f059f306a7746d6d59f706077036df6f2e0df1ba0bba7fbfb53f33a68b638b1622df27a0e0f42a4053f2aad19df747a707a43d111efb00001ff0f6f8bf1b00fbfb0fbfb30f880107355f155f1e055f2e0ad7df1e06d6d46d6d55f0e05d6df7008086b0e06df6ffd0df1b00eb0001ff70d5fd5f53fa10e0db0db0103c3c066f00442e063e0ce1df006d0db04bb044f2f1e015f00eaf1e06df6f470001ff1b0030f730ffbfb53f97db0db0e0fb20e067f2006ddb041e08cf006df6fdd0df071df00922df7030f753f318807078cf08cf0e0ea6df0eaf1e091f0e06d07048cf1e08e6df0086b76b6d510001ff0f6fcd0dff61df0fbfb30f07070f070fa75e062e06d1e0a0f15f15f06df40001ff3cf6f900001ff1b251dffbfb30fa70731215d46600e6020be1df666d5f2f066015f3c7035d6df40001ff7e0df1b30f30f0dbdb600cd0001ffdbf2fe81df 80))) (by decide +kernel)
def Zeb : List Zl := Zo Zi 256 10 (unB 68 0x6c28f008141c04120bc0de008141c04120000e8c08141c04120000c2908141c04120c40c0820141c041100c700820141c0412c28f00820141c0412000740820141c041200c090820141c0412098088020141c0412c28088020141c04120000c0b94141c04120000c0b90141c041200c2809b4141c0412c280820a4141c0412 15)
def ZjT : List Nat := [1821,2986,3833,3803,902,1674,7190032,1816,2893,1171,73,1332,3559,2924,7721472,908]
set_option maxHeartbeats 0 in
lemma ZjU : Zg Zh Zeb := capStepP ZjT (by decide +kernel) ZM (Zn 115 498 0 (Zb Zm 788 (unW 0x9c9cef21efef21ef0408b031f53f04bc0001ff35fe0f04f046c6c453f020001ff517df4231f44d9f9101ef2e46cd9f1e9c1b1e021f90010ed0001ff90f011ef999df0018f18f0cccc018fcccc021e06c6c0019bdfcc0cc9cbcb2cb0cbcb1cbcb99cbcbccb63df2e0eafecadfcc6ccb9c9c1b98f2911f011ef0120fbfb331fcc10018f18f110004f0fb040240067f0086f0530001ff09cb48b98fcbcb240cbcb7c431f1cb0b63df40098f1a0fa0f806b1eaf0e0e5f06c0e0cb49c9c1bcd347c797cc9e0f77c4afc0001ff18fbb7497c46c6ca4a6f474730001ff31f9d3f431fd3fd3f2431fd3f4b67df0e4cd9a47c449496c0e4d3f40e316e31170f47f70f135f3335f35f0e30e1e4f0e3bc2e3590001ff10e3450001ff13360f2e3c22df7c9f2fe621efbd21ef12e355f7e344f336c1e3db0df19c9c1b12127c7c318b2e168b64bb7135fe0f1636f04204a90001ff131f8f1df131f17c57cd1fdf14510348b1144f6cd111efcb0df9c1b07073c77aa0001ff35f6c07f1df6d31ff2f07bb0df19c9c371df9b02e10091f791f144f104006c30e033b90001ff10e06f1df1920df01407c4f2f040309b030a0f0800b13344f006c0e03ab0df59c9c1b337c2337357c47c75515175535fe0f7c47c515107c3a6fa6f203b90001ff533b5331f7c12ccddf54337c02e344f6c7d21ef7d21ef9c9cff21efff21ef0701f7f0f7f700e135f0f07df0f09dff7f1e3fe3f0b08dff7fa6f1e03f1df0053ff7f199dff2f00a0fa0f02cddff7f0033044f6c9b0df9c1b53ff7f70773c7ea0001ff3c6ca6f02f1df56df2f074c0dfeb9c9c1b3053f2e30070f770f735f30400230030e023660e06036d30a5fa5f70f4300a5f300300806b36b3006c0e06d360f60f9c9c1b30f7f372e30070f770f735f3066f4f011ef0035f35f230030070f023e3fe3f0e0eb033070f433233cb03003070f080a0fa0f6b3006c0e039c9c1b008b1053f270e06060bb0522df35f0004f2006c6c0200792f093e06cd111ef8b0df9c1b13c1770135f0b0001ff35f6ce8ffe1df92f6df2f7 94))) (by decide +kernel)
def Zec : List Zl := Zo Zi 256 10 (unB 60 0xc08144804120980c08681c04120a80c08681c041200c4c08681c041200c086b9c1c041200c7c08381c041200f9808141c0412e382808141c0412cec2808141c041200dac08141c041200e3408141c0412c2a3408141c0412d447008141c0412c7c7008141c0412c287008141c0412 15)
def ZjV : List Nat := [2986,2924,3803,1171,3768,8,7190032,1674,3957,1816,2893,327,3819,7721472,2921,5058688]
set_option maxHeartbeats 0 in
lemma ZjW : Zg Zh Zec := capStepP ZjV (by decide +kernel) ZM (Zn 115 498 0 (Zb Zm 824 (unW 0x3821ef350001ff1b351df70f3b7cbbcc58fbcc5f04f04f7c57f70fbb1cfbcd6f7cb60001ff70fbb1e29af22d3f3af227c271f71f0e271f2221fbc02f91f3b7cbbe1f1d02f832df081df02f2cb23031efeb1b4f07df10e40741bc1070f420e3fe3f40997df4099bdf004eb040244bc4070f45d0e4040a0fa0f400bc4070f00940e04130001ff43031ef11b44040044014155f1070f42040407c0041040cbcb20e407c45d0e405d6df10e40e0140404043031ef9c0df471df4409a0001ff1440141bc14074091f4402040adbdf004660001ff00e40cbcb24091f45d0e4040bc40f6df440074cf7df0e025f4c2f11b1bc0e1b06df0e104f170f140e1997df1bc17c9786f0e120e192f1bc177c95d1192f1219955f1bc0e1e1f0e144e18921ef8921ef5b21ef5b21efcc0440447f04f75d044066f466f44086f040177df00404f04f2f45d044066f466f0e400bc4e1f041e004f400e5fdf041b77f2a8b1eb1453f1047c7c377f1e0f0e10a4aa53f41240a7c0e4ebaa448beb2447c4eb11e477f18425f25f6b10e411e41b3e010e0cd3c00fbfb0b06df0e0e90001ff0035f35ffb22e067f450001ff0081f3c81f81f2d3f063f35f81fcb7df2e035f81f1b3e010e0f80001ff3c00fbfb0999df0e0e90001ff00fb0fb22e067f402df0081f3c81f81f2d3f063f3c81fcb7df2e018f81f3bc70df1bcd3917972cd3cd379e0f713c06c0001ff3cfb799290cd67f9793bcd96d9cdbb7995d3cd9f99101ef0e9cd98cd6b9793c0e965fdf991bcd391cd0cd20fbfb3cd90013c0e0fb090290067f0e07d1df099cdcd2909935f3c0900cd9a0fa0f806b94e091b00cd002fbfb3e0fb002067f081fcd81f81f2d3f0935f81fcb7df0e0a0fa0f0081fb70df11b118b1e14cd173c7c7c55d5de0f3b1d15d5dfb4490001ff1270df5270df67fd60001ff1270df17c57c5dd9f9101ef148b1e15d65fdf1b448b1440e0431f431f07c7c404f04fe0f104f04f066f414970001ff0e407c04f104f4431f447c47c4d9f9101ef448b440404f65fdf1b4412031f31f4e0f4bc0001ff3c0fb442067f2d1df431f445dd9f9101ef0e40465fdf 97))) (by decide +kernel)
def Zed : List Zl := Zo Zi 256 10 (unB 52 0xd0c0820141c0600d0c08141806c0814601e440600c08141a4406d0c08141c04a200c08141c0455c0820141c0455c28081434181200c0814581812c081434186412c300814340412 11)
def ZjX : List Nat := [1397,911,906,1414,908,3023,7190032,8,3833,3819,3961,1171,1113,5058688,2924,2161]
set_option maxHeartbeats 0 in
lemma ZjY : Zg Zh Zed := capStepP ZjX (by decide +kernel) ZM (Zn 115 498 0 (Zb Zm 524 (unW 0x1b9b3c0df1ecec09b9b01003311808b9b19b007135f35d044f05d0405d035d6df2e0333b1005d0acf1450df03409b04f2f040301b10fecec010f10100cc12e00b0e07c000b1010bb3b1cb012f01b0ecec00cc0066f0e00011ef30011ef1e0bc0e086f0e021e0bc0e0e1f008af8af82e074005d0cb0db022e01b10fecec01cc10e00b07c0e0bc13e03e2cb2e21b0ecec4e0cc4e05d6df2e086f0e09af4cb414f0cb081f0cb0f2f040b63df0cb030e088e0ab12fe8adf2b3babe62df21f220dfbc85fab85f273df2bc8f85fb40df24fab24f5d2b862df24f220df24f3e85d2e8eb12b13b1ab121f2b35f15d12b15d2b24fbc124f85f2b13b2b85f2b5d1c8f2b85f2beb11cf24ff2f7c21ef7821ef2b24f24f9b352df19b1bdbd44f9b5dbd9b19bbd2821ef121df1b0a5f030f0e0cc4e0581fe8f060600d3f0970001ff0e30df081f0f0edf0e008f0e0252df2e0bc6e06dcd0001ff6d0b5f002821ef450001ff1b551df0bbcc60e0a01f0bb57f6cb06c6069f052df60066c00bca2e090f6c002821ef860001ff340001ff06d0001ff0e0cc1e0314fa014f0010df014f008f007c07c00a5f0bc0e07c2e0660e062e0bc3e07a2df61f0008f001b21efb40001ffecec1b451dff0edf001f21f54f07c5cc500207c060511f46f0246f257c069fbbd60001ff5f40df500a5f842df4008ff91df2458f0a42df07c4f40df50e0bcb20dfb5f0191df0942df07c1e011f481df11fb20df004 67))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZqE : List Zl := ((((Zfz ++ ZfA) ++ (ZfB ++ (ZfC ++ ZfD))) ++ ((ZfE ++ (ZfF ++ ZfG)) ++ (ZfH ++ (ZfI ++ ZdS)))) ++ (((ZdT ++ ZdU) ++ (ZdV ++ (ZdW ++ ZdX))) ++ ((ZdY ++ (ZdZ ++ Zea)) ++ (Zeb ++ (Zec ++ Zed)))))
set_option maxRecDepth 16384 in
lemma Zav : Zg Zh ZqE := (Zc (Zc (Zc (Zc ZmL ZmN) (Zc ZmP (Zc ZmR ZmT))) (Zc (Zc ZmV (Zc ZmX ZmZ)) (Zc Znb (Zc Znd ZjC)))) (Zc (Zc (Zc ZjE ZjG) (Zc ZjI (Zc ZjK ZjM))) (Zc (Zc ZjO (Zc ZjQ ZjS)) (Zc ZjU (Zc ZjW ZjY)))))
def ZfJ : List Zl := Zo Zi 256 11 (unB 60 0xc0820141c048a00c4c08141c042d00c08141c64042dc7c08141c04102dc2808141c04102dc0820141c04102dc0814601c04102d00c08141804102dc08141c045c102dc08141c04a0102d00c08141c0410d900c08141c04112d00c08141c041025c0820141c04102500c08141c0410e1 15)
def Zne : List Nat := [1397,1816,2161,8188032,15155393,11723329,3051,3047,1674,1048,3023,1072,908,1171,3884,73]
set_option maxHeartbeats 0 in
lemma Znf : Zg Zh ZfJ := capStepP Zne (by decide +kernel) Zav (Zn 115 326 0 (Zb Zm 990 (unW 0xbc11efbc11ef130001ff2b1e79fd4fd4fd6fbd31338b12b13b2b382f12b12b0e3abf333b2babf2b357f2babf2b56ddf34b17f58f4bf8f2b4b4b317f4baaf33dbfbd84f384fbd82f384f332b01efbd68f381d8b880b8b8b0b8b899f99f3b8d8fab1d0b0b852f52f620df8e2bdf0b620df0bb3f620df0b8b0e8dbfab770001ffa80001ffc5f0b620df9e6b68f6b0b8b0b8bab3b20b29cf23b9cf88b2e857f889cf80bcf1df2abcf1df2090001ff2003df226e6bd4f0e6bd4f6b308b8bab101de01ef1006f9021ef1521ef0402012faba60df0e0617df0270001ff077f4ab0d1fd1f240446f10400860df1806bab6b0d8fabd8f00216df0860df00860df0ab04860df106b08ab800d8f00216df79f216df0079f04d4f0308d8b8dabf3f0abcd0ab01cf00d2f02022ddddd50df0f37df202270001ff0cd93f2ebf5c11ef2221f2017df220a30dfab8ab806b0dbfabdbf0e0a30df02a30df0ab017f2a30dfab06b08ab800dbf0079f0279f017f4d4f231338b1ab13bc8f382f158f121f23233f223b3b33f33f212fecf33f33f32370001ff29421ef0e23bd3b3fbd38bd6bbd6b3bd82fbd82f32bd3e90001ffbd2bd0e3bd6b38c8f8bd82f379fbd279f33d4f20d2f7a006f9021ef1521ef04901ef34901ef78b070f37df0e0670001ff020760df0a7d2f07c5f0b3fe60001ff20700420df73b0d2f0099f699f0821f806b00603af07420df70d2f0099f079f06b080079f07d4f00bdca7f0bdc12f57f0bdcb3fc5f0bdcb3f4af12fb3f57f12f260001ff0bc10df0b21f10f0b10fc10df0b10fc10df0b990001ff10f0bc10df0e0b10f0b79f10f0b79f10f0bd4f10f4f5f797472e2c60001ff22d22ebf5c11ef0e2d1f22d1f227f327f0e21dd6f1e20b2e24120df9890001ff0e4120df90e2cf1df2cf1df2282826b2120df90e4979f4279f22cf1dfd4fcf1df26b282098fa7f90e01e289f2960001ff22d1f22d1f29421ef2fb2df2230e2ab4e20710df9b90001ff0e0602e2d1f282826b2710df91e079f0279f2d1f2d4f26b279f79f820b8b0b8bab3b20b29cf2a3f9cf0bcf1df2abcf1df246f2003df228e6b0b885d11ef889b11ef88fe11ef886b6bd4f6b0b8b0b8b216dfab3b0e0bf10df0b3bf10df0b8bab3b2b58f0bf10df6b84f6bbaf0e6b102df3f11ef0e6bbaf6b84f6b6b0b88d2f79fd2f886b6b0e8d1f89b11ef879f86b46fb3f2b82f3b6221ef2b1d233f233f21d070001ff33f33f56ddf21f217fa3f22bf8fbb11ef6221ef2217f2aaf21fbdf6f84fbd84f2b82fbd84f2bd2b01efecf68f20b21f2b3bfe80001ff2b9b11ef6221ef2fe11effe11ef33f22bbb11efa70dfa1f8690001ff8bfbdeb12b13b12b121f2b182f12b12b21233f221d2b33f2b24af2b33f2b56ddfeb217f3b2f8f59f0e217f2aaf1bdf6f84fbd2b157f2bbdbd84f182fbd84f2bd2b01efb70df68f2860001ff113bf2b19b11ef9b11ef22fe11effe11ef2b212b2b2b1dfbd0001ff2b1bd30b30bab3b3a26df330b33b0b30bab57f12facf30b6b926df6b3d11ef6b85e6b80e6b0d11ef6b0e879f8879f88d4f886b 140))) (by decide +kernel)
def ZfK : List Zl := Zo Zi 256 11 (unB 64 0xc4c08141c045c120c08f8141c045c120c0814c81c045c12000c081418045c12000c0820141ca012980c08141c04a012bc0c08141c04a012a80c08141c04a0120c7c08141c04a0120c4c08141c04a0120c0880141c04a0120c08f8141c04a012000c08141804a012000c08141805dc12000c7c08141c063e 15)
def Zng : List Nat := [1816,1821,4063,327,5058688,1804,3051,1113,1072,3819,2082,1171,2088,3994368,2924,2421]
set_option maxHeartbeats 0 in
lemma Znh : Zg Zh ZfK := capStepP Zng (by decide +kernel) Zav (Zn 115 326 0 (Zb Zm 1031 (unW 0xd021efd021efd4fd4f550001ff440daf74408d78d4904070400402052f52f40065f089f0bd0df00e4024cf5df04064f64f82f404030e4b90001fff81df44000b344004046c8df443e04806b4530001ff4d4fd4fad408d4407440b7f4b7f022adf90009f0400b7f02058f440603df08bf044ebf040402464f64f0addf404030e4884024242b144000b3440e0400102df120df400baf084f04bafbaf806b4d4fd4fad7077f55df91af9099f05e01ef45e01ef070de6df900b7f089f09d0df0207027f99ebf092f064f64f82f92f056ddf56ddf92f7209027f327f919360001ff17700e81df0e720200b37900a26df090e099f04091e090039d4fd4fad340001ff3b8dbb46fc5fa3fbb58fd6f470001ffbb22ebf820001ff2264f64f0e264f220b0e2310001ff2b1e2ac8a0001ff1e221fa50df3bbb1da50df12fa50df2210f0e259f59fa021efa021ef08d0e193f02b02ddf6f8f0f8f002ddf02e26202ddf2f8f6f8f256ddf264f217f264f264f217f2010e02b102ddf0f8f02284f84f2b01ef264f2d4fd4fad0c9f91e099f99f3e02052f52f3e089f2e0204493f00f8f040e030e020203ae084f84f2e0b7f4e084f84f1e0d4fd4fad900d2fd2f4d0df908d1de8df600de01ef0020e60064901ef0e05eadf060912998d193f0902ddf69660368d68d0d91df0603060e0910910022adf2e0184f84f9030d10001ff0d4fd4fad3e08d0e099f99f0e0a26df0e021e0a26df0e089f2e0d1fd1f204a26df493f00f8f040e08800202030a26df0a26df6e0926df9be080806b0d021efd021efd4fd4fad0e0c90001ff98f0e08d0de01ef0006f2e02062e0617df0e04493f93f002093f00f8f040e077fce0710df3e094f2e084f84f1e0d021efd021efd4fd4f560001ff0e01d98f0e08d98f8d8e02052f52f1e089f0e044002093f00f8f040e030e088002029e0c36df6e0bafbaf806b0d4fd4fad98fc9f9008d10e0d2f0de01efde01ef2b1008d40e0d2f01f01ef1f01ef240089f03d0df088ddf98d493f93fd2f0496edf96edf31f98f24f8f131f14088ddf388ddf98d18d0fcabfc070860001ff98f31f98f21203031f08d098f198f004b1df98f00912e0484f84fab030370001ff0d4fd4fad008d0e098f0e0d2f0d2f022adf0e009f2e02060e0603df0e04493f1e02002ddf040e03ce0102df1e0baf084f0084f84f806b0d4fd4fad050001ff08d920001ff60e060e02293f22f8f6226220b0e2a21df0e260e20a3e02284f84f10f0e2d4fd4fad050001ff08d510001ff60e0dd600dd02293f2217f17f0e220f6220b0e2490001ff3e0001ff1e20a1e0dd002284f84f10f0e2d021efd021efd4fd4f670001ffab308b8bab108d1de01ef1006fab2b040303bab960df0e0617df02b077f464f64fab0cd0001ff493f0464f64f2b1040010e094f0e093f04 128))) (by decide +kernel)
def ZfL : List Zl := Zo Zi 256 11 (unB 64 0xc081418b804120c0820141c6404120c0814601c640412000c081418640412000c08141d740412000c08141d2804120c7c08141c0514120c0814601c051412000c0814180514120c7c08141c059812000c2808141c5c12980c08141c045c12bc0c08141c045c12a80c08141c045c120c7c08141c045c12 15)
def Zni : List Nat := [2986,911,1137,67,2088,7190032,1804,1171,4063,1816,908,2161,1113,7721472,5058688,3833]
set_option maxHeartbeats 0 in
lemma Znj : Zg Zh ZfL := capStepP Zni (by decide +kernel) Zav (Zn 115 326 0 (Zb Zm 1185 (unW 0xad820001ff0d2fd2f8dbb60fc00652f023ddf090001ff600b660aecfd2f0bbcf0df606dd00b1df6501df620aaf051fa0d2f0e0dd0068f68f10f060068f90f3bb50001ff160001ff9b540001ffbd08d1338b1003b3bf5ddf382f04082f03e23b3b2282f23b1d223051f151f9b9b01d08bd806bbd6bbd82fbd82f02d0001ff69b04e2d2f0e202ddf3e29b051f300806bbd6b30addf082f0dd22645df0e2160001ff0340001ff00d2fd2f8d0099f006f0e032e0f37df0089f0e022e051f751f0e0b7f0b7f009f009f0e0808064e0a4d2f0082f00dd0001ff020003df1e051f00d2f009f00bafbaf806b0dd00bf1dfdb00160001ff10fb40001ff10f08ddc0b0e00b0e00b051fdc51f10f10f0c5f010f06010f0600b2d2f023b5f0df2fa1df1d210f051f0b1e0dd00bf1df20b2bc11efbc11efad8b7f08d7900b7f0400b7f089f001f03051f8b51f9ab0602311ef22311ef06094ab0482f7b0001ff0406b024aaf851f3e8dd1e86b88aaf8b40001ff808d98f699f094f0060e089f0603660fcabfc060206094bd2f04b3b60fb2df606b6208851f3e8dd1e86b88d1f4bd1f8ad4348b1443601ef48d4de01efde01ef8d1106f414de6df44241d1e4fc4617df414565df11e42493f93ffc4e4ab04424243601ef03601ef0e42b14400e404aaf451f0e40b434d8f0e494f4dd0e468f4ab400e4ad74d2fd2f8d18d199f106f4146111ef36111ef711de6df41f37df4489f4ee0df72477565df7db793f93fd2f4482f1417f17fdb720e4f3f0f3f474f5ddf2bf5ddf104a40001ff0e720247404aaf451f14d2f409f41bafbaf4431dd0e468f46b1df70474addc0b8d18d0e101f8d0b11d040001ff565df0b2293f93fd2f4e2f3fb60001fff3f0e29b0001ff2b1e2901df0e2aaf151f1dc0e1dddc1268f25b1df210f0e2ad44001f1d443601ef08d4de01ef1006f42b04020b90001ff4400fc0617df02b02d44ab040fc0fc042b1440fb2df4077f0e4fc0fc0442b144004400aaf051f440760001ff440d8f0e094f0dd0e068f68fd1f40068f68f445c11ef5c11ef2d08d7ab0ebfebf8d747f0e0ab0ebf00e2dd2fb6df2ebf289f246f2293f0e293f2017df017df0e2aaf051f70aaf0cf5df0ebf0e0dd0e217f2ad45e8df90e4099f99f70905e01ef002052f52f4040deadf0089f01e0df02d2d40242d44ab04082f404030e4ca1dfeb44003344004040aaf051f40b7f0e0dd0e068f40034ad949bb97998d9f55df93b9de01ef552912f1e94901ef0e95eadf9ce0001ff0e9292d98d9ebf47f99f5ddf1e933992929398d18d92b1996933996940e9aaf2e922adf99dd0e968f0e939610001ff4ad4404008d44099f99f7090e0204040e089f0ed0df040242d44ebf04082f40408840242430e4ba1df14400334400926df90e40aaf0aaf090aafaafdd04040aaf48480aafaaf6b4ad44012f7445e01ef08d4de01ef5006f4bb0402036f440040617df0ae0001ff02d0e4024ab0404404077f0e42b14400f40df0e400aaf051f440120df44040e094f0dd0e068f40044 138))) (by decide +kernel)
def ZfM : List Zl := Zo Zi 256 11 (unB 56 0xfc0c08141804126c0c0814180412a80c08141804120c7c08141804120c3008141804120c2808141804120c4c08141804120c0880141804120c0820141804120c08f8141804120c0814c81804120c0814601804120c0814341804120c0814f41804120c081419540412 15)
def Znk : List Nat := [2988,1951,1414,1397,7190032,3896,1048,3023,1107,3884,2924,906,2153,7721472,5058688,1427]
set_option maxHeartbeats 0 in
lemma Znl : Zg Zh ZfM := capStepP Znk (by decide +kernel) Zav (Zn 115 326 0 (Zb Zm 895 (unW 0xad0b0b3f60001ff0b6111ef30b0b366366eb6365df0b6658fdd60b320b38d0b0d0001ff610001ff5b0001ffeb636ddff60001ff60b30b330b365f0b30b3dd0b30b3ad0b0b3f5ff5ff60001ff0b27f30b0b360b327f0beba0b31d8df1d8df60b327f0b58fa565df0b2296edf660001ff25b0001ffeb2d2311df2d20b368f68f0b330b365f0b30b3dd0b3b4f0b2710001ff0bad0b0b0dc0010b06030e00b06030e00b0d1fd1f21310710001ff5b0001ff107e0001ff0926df0b0b392adf10f65f0e00b0dd00b010f03adba0df0b01a0001ffdc2b10fc12b1006fcb0001ff60eb00fc0eb12b0d1fd1f22bfc0c40001ff2b107e0001ff0051f110f0c10df2b0b0d8f00216df00dd0e01adaa0df0b001fdc01f090001ff0f5fb60001ff3b02b060060ab0001ff1d8df023ddf740001ff607c0001ff630001ff0d0001ff0d1fd1f2b20001ff2e0001ff0610001ff5a0001ff121df0ea1df1c0001ff0051fd40df10f0c10df210001ff0b0c31df1e02311ef0e0d40dfad9a0df0b08ddc8d1cff3f0270001ff3b02b060fc00670001ff0d6f0dddd60090001ff0096edf6c0001ff2ebf320001ff2217f17f5a0001ff021df21b1dfec0001ff2051fb30df10f00b0dbf1e0dd0e017f2810001ff10f0b0c60001ffdc10f10f65f0dcdc0b010f099f99f60d8f065f00b010f0601e0001ff065f00bdc10f0210fdbf065f710001ff5a0001ff290001ff0960001ff010f051f0bc36dfc10df0b0e0dd0e068f0baddcc9f0b950001ff0b1dc1fc1bb8a0001ffdc2b1610bdc1f5ff60001ffbb290001ffdc610b8d1670001fff5fbb96edf96edf960001ffdc210f0001ff1740001ffab0001ff2d0df1dc1dcdc17b1dfdc10f10b0e1dddc1dc1550001ff2badc00001ffeb10b1dc12b1b7f1db7f2b2b11d62b1770001ff6eb63b6eb64f217f3b2f8f62233f17f2151f165fe90001ff110f1c10df2b0b12b1c1f6dd1af62b01efdd0001ff2890df10fad10f010b051fdc51f110f01c0001ff0109f0216df000b0e00b10f40001ff10f0d1fd1f210f2b10050001ff0051f165f00102df60b0dd0baf001addc0dc11c9df0b66099f02e0001ff060660e0606027f0b10f30001ffc5f607f0001ff62060051f165f0009f0010f060dd0e01ade00001ffb7f0bb699f006fba0001ff604901ef0b4901ef660606006060a650001ff0b7fbbd6f6017f17fd11df62060051fa65f0e099f010f060dd0e090f3b8bfadf00001ffdaf670001ffb3f6c5f60be80001ffdce40001ff9a0001ff1afb7f3bb7ff60001ff33f2b33f33f6636ddf411df6ea1dfc5f6311df64f21b1dfc5f233f33f6220f622b3f51f61f65f1d61f3b610f2c0001ffc10df840001ff0b61f4addf001df6fa1df7d0001ff2e10001ff10fad10f0dc0b0e00b051fdc51f10f10f07a0001ff010f060dd0bdc02311ef0dd00bdc0650001ff3b3b010f0d1fd1f210f4addfb40001ffdd0051f0b65f0e060445df60b000baddc0dc14901ef60e0365df0b661d8df00ed0001ff06027f0b10950001ff670001ff6061d8df0801df620051f165f1e0dc0010f06001 140))) (by decide +kernel)
def ZfN : List Zl := Zo Zi 256 11 (unB 60 0xc280814601c0412c4c0814601c0412c082014601c0412c083814601c0412c08f814601c0412c099414601c04120000c08164004120000c0814c0041200c7c0814c004120000c081444041200c0820144404120000c08169c04120000c08201804120980c08141804120bc0c0814180412 15)
def Znm : List Nat := [3803,1821,2986,1688,5058688,2096,8,3961,1332,1171,2407,1414,3047,7190032,2924,7721472]
set_option maxHeartbeats 0 in
lemma Znn : Zg Zh ZfN := capStepP Znm (by decide +kernel) Zav (Zn 115 326 0 (Zb Zm 855 (unW 0xad0e08d78d0f3f08d4e0a2f0e0cd1e052f0e0dddd0e0d2f1e020e096edf47f4ebf0db0093f0581df093f93f20017df5e0dbf7e093f002c0df0e0460001ff70065f08d78d4e0206df0e031e052f2e0e2bdf065f5e07400d1fd1f70dbf065f0e0481df5e0c36df2e0806b2e0050001ff2bad910001ff08d1a1710075682f0a2f2b603660652f0e01e60e0610001ff660206056ddfa1064f502ddf060281df664f64f2064f600165f1e0420df2b71082f09b030e02b01ef013b260001ffad0b0df08d7aa7700776006fbb606600590001ff660652f0e066dddd0e06060601701efa707760060606600765f1e07700471df060e02b01ef07990df0ad008d0e07065f065f1e009f0206df0e031e052f2e061e009f009f2e0a41e0d1fd1fdb0009f0571df4e065f00102df0e0806b00baf084f00950001ff01c0df008d0e07065f065f2e006f4e071e052fbe0741e0d1fd1f70e0f6f5e065f3e061e0baf0baf00ad0b38d0b351f694f94ffc2b68d352f3f5f3639cf6351f0b761df5b0001ff2b636351f365f0b30b0e30b3adfa0dfabd2fd2f8dc5fa7f2b694f94ffcab63b52f6f5fab6617df69cf63f0001fff6fd2fab3e0df36f2b664fa3f6abb60df65fabab09fab6ab6abb60dfadabab001f8f0001ffab13601ef0fcfc8d1de01ef194f006fab60452f0f5f0fc0617df094f2b94f0eb4ab0a90001ff4fc0f5f42b194f064f4001ab02a0001ffabab0d8f0fc0216df094f1e04adea0df46f8dc8f2b694f94ffc2b68d21f52f6a3f669cf62d21f2a3fd1f22bd1f264f33f221f5cf65f46f5cf2b68d0001ff6cf1df8f0001ff2350001ff2badda0dfeb8d12b13b12b1c5f2b182f6a2f2bfc168deb52f63b6633f2b33f656ddfeb23b64f2f8f62264f33f21165f351df12b1bc0df2b5cf1182f68d0001ff62b01ef590001ff2ad80b8ddc0b694f94ffcab6e27df0b52f6f5fab669cf60bdcab3e0001ff2b6220df68865f5e83b250001ffadca0df46f8d1da7f2b1d94f2b670001ff8dbc0001ffb35df830001fff5fac0001ff430001ff56ddf21f2a3f64f264f33f221fc1f65faf0001ffc1f09f2b840001ffc1f1afc1f2bedf250001ff2ad0bc9f0b3c0001ff0b94f94f0b060a7f3094f94f3601ef000b052f52f606111ef352f05e01ef000b0d1fd1f20b30bf3f0710001ff3b0001ffeb064f070001ff00b084f84f0b00365f0009f2e03ad0b0b3f60001ff0b38d11c9df0b66fc2bfc1a7f68d352f6f5f58f60b3d1fd1f20b38d10d0001ffa40001ff2b1a7f664f611df60b30b330b365f0b322adf1a7f30b30b3 116))) (by decide +kernel)
def ZfO : List Zl := Zo Zi 256 11 (unB 65 0x2f020532070104818f81029903808240c280814c81c04120604100a640e0209000302051e070104818501028f0380824000c0816981c041200063e04300e020900031f0518070104930181028c0380824bc0c0814601c0412ea06040a300e02091b03020518070104950181028c03808240c7c0814601c0412 15)
def Zno : List Nat := [2986,1821,3833,1137,5058688,262,1414,1171,1816,4063,8,2161,2924,7190032,3819,7721472]
set_option maxHeartbeats 0 in
lemma Znp : Zg Zh ZfO := capStepP Zno (by decide +kernel) Zav (Zn 115 326 0 (Zb Zm 1005 (unW 0xf521eff521ef0071df0bde8df0f55df008d0de6df360e0f55df01c9df61c9df004901ef027f30b05e0dff55df6de8df068d030051f30020adf0f55df0030dd0e03ad0e08b10e0fcfc00de8df10006f2e0fc0fc0de6df1e060e0f5f00617df094f094f2e027f110092f00f5f01094f0eb3e051f0e00b1e0fc0216df094f2e0dd1e0ad0e08b12e0f55dfcd0082f82f1e094f00ab0e064e0de6df1e0dddd1e089f0e020e027fcd93f7ebf092f082f093f0191df093f93f20017df0e051f4e009f3e0dd0e017f0280df1ad101127f327f3110071f55df3631082f0eb060de6df30e033660082f08e0001ff660206027f364f1064f92ff8f060eb664f64f2064f30051f31e00b1331082f09b030dd0e064f3ad2b0df08dc5fa7f60ab003660206060e089f06020dddd60adb0db21f60740df62060051fa0009f00806b0dd0e0dbad0e08d01f8d008d0a7f00ab3e0cd0e024e0dddd1e089f0e020dddd0001f93f4ebf0db0960001ff093f0581df093f93f20017df0e051f4e009f3e0dd0e017f03c0df808d7a7f60ab0036606b06060e089f0602060a70782f60560001ff620608851f88420df3e86b8dd1e89021ef9021efa7f0ab7e2ddf006f06f8d7de01ef794f04089f0ab05c6df006f0617df094f047f482f04a2f006f4c90001ffbb94f040051f709f0ab0206df006f0216df094f0dd0e041521ef1521ef02b1e2ddf606f06fc0600605c6df006f606f0f5f00a102ba2f606f06f5f060051f102b0206df006f00fc0dd0e01ad0c9f700a7fa7f1e0a7f00e2ddf0e032e052f52f1e0deadf0089f6e07074f3f0082f001d4e084f84f0e051f00b7f009f3e0dd1e0ada007508d1f55df600e2ddf2b60368d68d01e60064901ef0e05eadf0a7f6a7f03060a1dbaa8d105f5ddf6a7f03b66060e0710a10022adf0a7f0a030dd0e01ad70077077a7fa7f6600a7f60006f76066006652f52f0064901ef0e089f0603060a1e76111ef70782f603b66060e0770770009f007030dd0e07ada0abba0e788ddf782f82faa0aa7fa27f706f47faa33aa6a073788ddf8b88ddf0e70a727f0e789f7aa27a7565df7db747f2d782fa2da881dfa2d2d27fdadf7a0a0e7a0e709fa7a737dd77a2d7670df0ad3e08d009f09f1e0a7f0006f0e0880060e038e089f6e070740082f00e90001ff2e0926df72e009f0e080806b0dd3e0ad0e00d0001ff71e08d18d02b0e077f4e066e0310001ff4e0a400db0e0bb02b0e0681df3e051f0e0420dfce0dd1e0 112))) (by decide +kernel)
def ZfP : List Zl := Zo Zi 256 11 (unB 64 0x6c0c0820141c0412a80c0820141c04120c280820141c04120c4c0820141c04120c088020141c0412000c096c141c0412000c09b4141c04120c0820a4141c0412000c0868141c0412000c0838141c0412000c083c141c04120c08203c141c0412000c0aa0141c0412000c0816b01c0412000c0816ac1c0412 15)
def Znq : List Nat := [2986,2924,3833,1072,2421,3023,5058688,1171,902,1674,1816,908,73,3994368,7721472,3047]
set_option maxHeartbeats 0 in
lemma Znr : Zg Zh ZfP := capStepP Znq (by decide +kernel) Zav (Zn 115 326 0 (Zb Zm 1133 (unW 0xd80dfebad0e3f5ff5f4a0001ff327f3e38b3eb0e38b3eb3eb147feb33790001ff363327f3eb1a2e227f2e23afeb0e2841dfeb22565df1e256ddf202ddf0e256ddf223368f68fce3dd0e256ddf2b60001ff3c80df1ad33010a26df0388308b310e3a26df3a26df3007130603a26df040020303a26df0e0333af10e0741df13030233a26df304f8f04030926df0e39b00806b36b3030dd0309b03d021efd021ef12ff40001ffad7b0df308d18d12ff3f012fcd3c840dfdafab010740df21f3bb3f003bbb3bdaf3c0103b690001ff6040d2f01e2dddd22f37df1e212ff80001ff0e25a0001ff3d0001ff0e217f2e2f8f3e20330df9b030dbf1e0a30df4c0001ff330df330df00dd0e217f2d021efd021ef12f140001ff4c0dfbd30990001ff19b9b0113371889b03b9b12f9bdbf0dbf072a0001ff309b0604aedf4d8f00302060065f03312ff80001ff0e05a0001fff11df720df0349b029bdbf04f8f040309b03c36dfbd30806bbd6b3baf00057df057dfdd0e068f3780df1ad1c9f3fb0001ff0e38b2e1bb7112b0e18b0e131e1d2f12b0e161313f37df351f01ef1f01ef2361333af1550df13f20001ff1550df138d1d6ff5f5160001ff121f8f131f1331f313113ae0001ff19b133110b13313dd3313ad8b31338b1ab1bb2b38b12b12b3e21af2b0e2c40001ff2b5e2d1fd1f0e2d1fd1f1e2338b3816b31f5ddf3dd1e2ad8b38b238b8babebbb8d0001ff3694feb62eb660e3623663d00001ff638b8b191df56ddf92feb6656ddf36338b388b68f68f6b38b3dd338b56ddf3480df1ad13112b3131171f3febf3f1e131e12161de6df0e3050df33190001ff1050df123613130001ff1050df1eb31091df92feb121f8f192f1392fa26df3313118b1339b13313dd3313a50001ff2bad6b0dfeb1318b1ab1bb2b2b15a0001ff12b1bb2b3e21af2b1e2130001ff2b5e2d1fd1f1e2d1fd1f1e211f81df1816b2b6b12b1950df1dd1e23bf50001ffad5b0df3bbb31af8bc8f2d6fbbbb260001ff62a0001ff12f625e0001ff66db6db62dbdddd0e6510001ff621f17fdb21fbbdbd6f66bbdb621f15f3b15f8e80001ff6b15faf0001ff6dddb67c0001ff17fdbad810001ff7bb727f327f78b72b706fbb2b2b72bb22b61e7b7f727677020001ffbb47f7c71dfbb7740dfbb272bd1fdb7db0e7b7f7876b72b7dd777f0001ff7050001ff2bad3b0dfeb112b1712b2b1127f327feb1e12b2b11522b2165515b7f571290001ff2b250df525651440001ff2b250df5eb13b4af5dafa3f25f8f2bdbdb5db11971dfb7f12b1cc0df2b719bff0001ff30e1dd51e50001ff1ad8b7f0d2f7a26df3a26df08b72b0216df216dfab0d2f0216df216df6b06040f37df0d2f020600820001ff0520df4d2f0b7f4ab0242bd1f040884f8bafbaf88d2f8bafbaf886b88420df8dd8baf884f88ad0b0d2fd2f060001ff0bf55df34901ef3006fab3601ef004901ef34901ef3603601ef8b3601ef060de6df300d2f00602052f52f6027f30bd2f076d1f01a0001ff62030a26df030d2f0e0806b0dd0e03ad0b00b33094f002360ab06030e089f06020603d1f0b0d1f92f271df6d1f08b6d1fd1f20fb2df30030e099f0806b0dd0e0d1f3 145))) (by decide +kernel)
def ZfQ : List Zl := Zo Zi 256 11 (unB 64 0x7cac08141c04120000ac08141c0412bc0c2808141c04126c0c2808141c0412000ea408141c0412000c7008141c04120c28f008141c0412000de008141c041200007408141c0412000c099c141c0412000c0908141c041200980880141c04120c7c0880141c04120c280880141c0412980c0820141c0412 15)
def Zns : List Nat := [1821,2986,3833,3892,7190032,2893,73,3803,3961,262,3754,1171,2924,7721472,1414,5058688]
set_option maxHeartbeats 0 in
lemma Znt : Zg Zh ZfQ := capStepP Zns (by decide +kernel) Zav (Zn 115 326 0 (Zb Zm 1010 (unW 0xadab0fc1194f94f51f006fab2b0ab06f0001ffabc60df0452f0f5f0e094f2b94f0ab0200001ff4eb40f5f42b1040ab08bab8b0051f1d8f00216df2e04ad1e8b51f8babfa0001ff8b52f8babc60df2b3d0001ffc60df8b8babf5f190001ff82f2b6d0dfc50dfc60df8b51f8bd8f5e8badcd33003bcdbb0001ffcd301cd00bbcd0cdf55dfcd0010a7fa7f600a7f0297b0001ffcd00952f030dddd61e0a7f110001ffa7f0cd993f93f29993f9ebf47f99f5ddf3c93f0017df90e0330df90cd9a030dbf0022adf2e017f9adcd33048b8b3bcd348b8b21fcd04ea0001ffcdbbcd488ddfcdcd90cd927fcdeb4afb0001ff447f221d8df1d8df2288ddf252f0e2dddd2e23b2966df4e282f296edf2d6fdf2204330df94cd9a434dbf0e490e296edf2ad8b308b708b78b51f0ab0600f3f0252f0e252f52f22f5fdf0e2e00001ff7e282f1e2051f7806b0dbf1e01e2ad8b22e8b2a3ff5ff5f0bbb8b27f8b2b7b0001ff6a40001ff4f0001ffbb8b52f8b231f1d8df1d8df6f60df31fbb31fd00001fff60df0e8b36ff5fbbf5f31f82fda0001ff96edf31fd6fdf31f31f0e8b88b6b8bdbf4e8b96edf8bad0eab1e0720ab7cd0010640001ff0bf0001ff840df1e0452f52f0070dddd260df02452f52f2e0d00001ff001fcd93f446f840df93f93f24ebf731f482fd6f93f0017df400ab7ab010abab00ab7dbf4e017f4adab308bab0fcab3f0001ff51f0ab060060252f0e2dddd3e25e0001ffce2051fab806b0d8f1e01e25c0df865f0e8b51f8bfcab0c0001ff0b8b0bd2fe20df0b2c0001ffe20df8b8babf5f6e0df82f791df5d0df0be20df8851f865f884f4e8ad0b330b330b0b39c0001ff0b2b2b78b2b67352f33d2f0b2360b3300001ff0b30bbbbb74a1dfbb2782f2bf20001ff30b30b30b0b380b6b30b0e30b3ad0b33f5f0b230b0b327f0bf5fbbbb72bbb67352f3f5f30b0b2360b3a00001ff0b30bb3fbbf5f78bbb2782f3a0001ff31f30b30b30b0bf5f380b6b30b0e30b33521ef3521ef0fc0001ff0368df0c9f08b51f0052f52f0b0f57df0c9f0de6df300f00001ff088ddf04c9f05e8df48b51f482f5b0001ff030084f84f0b023f0c9f08b051f32e03ad1308b0e1368df100194f94f0006f7101194f94f00452f52f0030040001ff1bb0f5f0fc0440e094f194f088ddf141031f4fc0f5f45b0001ff1441104000e100b13010fc0ab10011216df2e04adab88ddf388ddf017c9fab00cd0010640001ff0fc005a1dfbb00452f52f0030ddddbb00d2f0240e0300001ff088ddfcd93f4ebf731f4dafbb93f93f2482f491df93f0017df400ab7ab030ab00abab00ab72e017f4e80dfebad3c9f321f330305b0001ff3eb0e351f351f300b7f7b7febf5ddff5ddf3082f82f60f5ddf382f82f51f04082f82fb7f02052f52f30de6df352f0deadf00333afeb0082f0a41dfeb303064f64f23364f64f51f3064f64fb7f4f8f04064f303084f84f30051f365f1e01e30addf082f1e064f3 134))) (by decide +kernel)
def ZfR : List Zl := Zo Zi 256 11 (unB 63 0xd0c08141c0600001810283c880c0031f020807010480000604340e0209000fa008141c0412d818f81028380824003aa0205070104800676040a0e02090c7cac08141c0412 9)
def Znu : List Nat := [2924,1816,3819,908,1048,4063,1171,7190032,1804,3833,3051,3957,902,7721472,1072,5058688]
set_option maxHeartbeats 0 in
lemma Znv : Zg Zh ZfR := capStepP Znu (by decide +kernel) Zav (Zn 115 326 0 (Zb Zm 486 (unW 0xad1e80b8d8b880b926df8b88abd2fbb0b926df0b880bbb0b01fd60df0b926df8b88abbb12fd1fa3f0bd60dfad80b8d8b0b8babd2f3b2e25b1df25e82e2d1f0e2886221ef2bad9b0dff5ddf42b148d0e1422b21406fbb2b2b414561df2bf40df1e42b2beb4402ddf2b23e410addf42b1e42b11e47521ef950001ffad8b0df21f8dbb2bcd0001ff2bb7fbb2e2220001ff3e2d1f0e23b950dfaa1dfbb2b9c0df950df1e2adab308b8bab108d1100d2f04020f30001ffab61e02b0eb404193f04001806bab6b5e04ad77f33044c0001ff77feb77f348b8beb104bb77f488ddf0e10a127f106f47faa440a427f1248a0001ffeba1e4eba565df144eb42d2d2442d4eb12d4fdadf440468f68f11477f1a4377f31e410e42d4ad8b300e8b70368df8b8b78b0ab060060402052f52f605e01ef0e0d50001ff08b4ab02405e01ef4ebd1f040078084f84f6b003601ef3e04ad8b310e8b18b8d1ab1d2fd2f0b2b1de8df8b8b11d2fbbd2f2b8b4901ef1213af2b62b77fbb1620001ff2b560df2b8b8d12b1d1fd1f22b3c0001ffbb2b1d1f2b77f560df18b1816b18b11de01ef18b18b1ad1ab11e011001e100110006f7104400106f0001ff1c60df0442e010eb14410d1fd1f9f0001ff4eb1440411d1f040e00e108b110e0114e04 59))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZqF : List Zl := (((ZfJ ++ ZfK) ++ (ZfL ++ ZfM)) ++ ((ZfN ++ ZfO) ++ (ZfP ++ (ZfQ ++ ZfR))))
set_option maxRecDepth 16384 in
lemma Zjv : Zg Zh ZqF := (Zc (Zc (Zc Znf Znh) (Zc Znj Znl)) (Zc (Zc Znn Znp) (Zc Znr (Zc Znt Znv))))
def ZfS : List Zl := Zo Zi 256 12 (unB 56 0xa80c08141c04120c7c08141c04120c2808141c04120c4c08141c04120c0880141c04120c0820141c04120c08f8141c04120c0814c81c04120c0814601c0412000c08141804120c08141c6404120c08141c0514120c08141c045c120c08141c04a0120c08141c04102d 15)
def Znw : List Nat := [3961,1137,1691,1154,2342,1048,7190032,906,3047,3833,2924,3023,2421,7721472,5058688,3819]
set_option maxHeartbeats 0 in
lemma Znx : Zg Zh ZfS := capStepP Znw (by decide +kernel) Zjv (Zn 115 129 0 (Zb Zm 878 (unW 0x430001ff84bf6b888b830b888b830bab3af880b80e30b3a90001ff0b885bf5bf2835bf0bab830001ff1d0001ffdaf30b465df0e6b85e6b86b6b4bf510001ff0bab01f8b01ff6fabe77df3af8201ef2b36fcf4df3b36f58ff40dfa60df2ab3ba80001ffa60dfa60df008dfaba60dff8f2bd30001ffa60df5d0001ff5bfa20001ff9d0001ffab2b3fab008df020001ff9e0001ff2b36ff40dfa60dfabe9f860df8ab6bb3f6bababe77dfabd45dfab785df860dfab860dfab860df4bf910001ff0bab14cdf8b14cdf46fab8bfe90001ffb50001ff7a0001ffabcf0dfcf0df3ba80001ffab490001ff2d50df22d5cdfd5cdfd50dfd50dfa76df2d50df2240001ffd50df2d0001ff745df26f4dfc30001ff229d0001ff745df2b46df22abe9fa30df8ab6b1eab785dfa30df2a30dfabc87df2e10001ff6b88c90001ff8b880b8b8b0b8b88cf0dfcf0dfa80001ff8ab490001ff0b0b88620df80b620df0b890001ff620df0b5bf8b8828ab830001ff1d0001ff820001ff0b620df86be9f6b775df1e6b785df6bb86df0e6b118df6b4bf8b695df0b3b0b0b8b8be77df270001ffbb8201ef8201ef5c0001ff0e8b0b8b0ba76df0bbb20b8b8b0ba40001ffe60df0b5bf5bf14cdf8b4af008dfbbe80001ff8b28b1d0001ff310001ff0be60df0b8b0b8b8b0bef0001ff8b88b6b0b8b785df0e0b8b0b3b4af4bf020001ffb3f21f0b2b8b560001ffe90001ff2b3b46f2ba74df850001ff6b0001ff2b46f233f233f223b1d33f33f2dafb40001ff33f33f1d084df2dc0001ff084df2c85df230001ff22084df221de9fbd7d0001ffbd82b6b360001ff6bbd2b785df785dfa74dfbd2bd8a0001ff084df2720001ff84bf6b0b8b88e9f8be9f0e8690001ff80bd31df8bd45dfab46f0e0bf10df88f6f8f10df80bd31df690001ffd31dff10df0b5bf8baba80001ff88282bd31df930001ff0bf10df6be9f0e6bc31df4e6b4bf8b0b8b8ba94df0b3b0be50001ffcf0df69c0001ff8b8b6826df0b60b6002df6a50001ff6268b67cddf0b5bf8bcb0001ff540001ffa74df470001ff6ad0001ff8b260b60be9f0b8b0bd31df8b785df688b6b60b68b0b4bf830001ff3bbb57fcf0df6cf4df3b36f57ffcfdf0bfcfdfe90001ff8b6bb6bb66cf0df360001ffcf0df626760df68a0001ff5bfb50001ff1dbb960001ffcf0df6890001ffd6f26bb621fe9f420df21f420df3b785df785dfcf0df68b90001ff6b6bb63a0001ff420df4bfa40001ff1cf4afc19dfdaf970001ff58fcf0df8bfe80001ff670001ff008dfdaf270001ff690001ff5bfe60001ffc90001ffc50001ffdaf2a0001ff260001ff084dff90001ff750001ff12fe9fc10df21fc10dfd31df12f785dfc10dfb3fc10df5a0001ffc10df4af8260001ff6b0b8b0b8bab3b20b29cf23b9cf88e9f8be9f0e8008df3b008df0e8c5f0e8c08df9cfc08df80b731df2ab731df2b3f731df2b32df2286be9f6b6b384df6b6b785df6b384df6b6b631df0e6b4bf8b0b14cdf8b14cdf0b8b3b3b826df2e2130001ff20a4df0b22745df25bf2084df25bf2af1df25bf2090001ff0e2460001ff0e2e9cdf2e9cdf0e20be9f0b8b0b8b785df0b22731df25bf29f0001ff2826b24bf560001ff3b008dfbbb3f57f008df12fbb0e2429df224af225bf26f4df520001ff22084df0e25bf27cddf0b7cddf0e2d90001ff1c0001ff1e29cf2e21de9f120df3b008df120df790001ff785df120df22731df22826b24bfd60001ffb3fc5fc19df1d612fcf0df61e2002df24af225bf2745df22c85df920001ff0e25bf20b0e2ad0001ff4e21de9f710df1d710dfd31df46f785df622731df22826b20b8b0b8b21f3b0e0bf20df0b57ff20df0b5bf8b12f57f12f4af0bf20df4bf6be9f6be9f6b3b6b4bf6b4bf0e6b4bf0e6b1af6b4bf6be9f6be9f0e6b6011ef4e6b 173))) (by decide +kernel)
def ZfT : List Zl := Zo Zi 256 12 (unB 56 0x980c08141c0412bc0c08141c04126c0c08141c0412 3)
def Zny : List Nat := [2924,2986,3833,2088,3884,1171,7190032,262,3803,333,3299,1816,7721472,5058688,3023,3047]
set_option maxHeartbeats 0 in
lemma Znz : Zg Zh ZfT := capStepP Zny (by decide +kernel) Zjv (Zn 115 129 0 (Zb Zm 182 (unW 0x4bf0b695df0b190001ff0b0b3daf0b3e9f0bc05dfab3af23e74dfe74df0b3826df0e30b3c90001ff0b0b320b3e9f0bab830001ff1d0001ffa20001ff30b83384df384df6b33e9f30b30b3d5cdf330b34bf0b0b3675df675df590001ff0b3675df0ba94df0ba80001ff0b8201ef2bdaf2358f0b0b1e30b3740001ff0b0b320b314cdf0b5d0001ff1cf2ba20001ff30b836b330b30b30b3d5cdf330b34bf0b0b3008df008df3af0b3675df0b0b3f50001ff0b37cddf0bc05dfea0001ff3af220b32320b2640001ff0b0a4df0b221af619df28e0001ff619df2a1adf2283118df118df6b330b30b30b3d5cdf230b619df2 30))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZqG : List Zl := (ZfS ++ ZfT)
set_option maxRecDepth 16384 in
lemma ZqH : Zg Zh ZqG := (Zc Znx Znz)
def ZqI : List Zl := [([0, 1, 2, 3, 4, 5].map xN, 11, 2)]
def ZqJ : List Nat := [908,3313,2924,1171,2986,1048,1414,3803,7190032,3047,2161,1332,3961,7721472,5058688,1816]
set_option maxHeartbeats 0 in
lemma ZqK : Zg Zh ZqI := capStepP ZqJ (by decide +kernel) ZqH (Zn 115 18 0 (Zb Zm 35 (unW 0x3d01eff60001ff46f2dbdfc8f1cfc8ff07df46f3b9cff20df9cff20df9cf670001fff20df1af770001ffa80001ff970001ff58f370001ff9cff20df21f6b21f6b12f6b9cf6b12f6b 9))) (by decide +kernel)
lemma ZqL : Zg Zh [([0, 1, 2, 3, 4, 5].map xN, 11, 2)] := ZqK

def T_raw : Nat := 18216181103871868979
def wit : Circuit := ⟨[⟨.or, [0,4]⟩, ⟨.and, [5,4]⟩, ⟨.not, [0]⟩, ⟨.or, [5,8]⟩, ⟨.or, [7,1]⟩, ⟨.and, [3,2]⟩, ⟨.or, [6,1]⟩, ⟨.and, [9,12]⟩, ⟨.and, [4,1]⟩, ⟨.or, [11,14]⟩, ⟨.or, [10,3]⟩, ⟨.and, [13,15]⟩, ⟨.not, [16]⟩, ⟨.or, [17,18]⟩], 19⟩
lemma wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
lemma wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := Zjz wit_legal (by decide +kernel)
lemma upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
lemma lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact Zem (T := T_raw) (Tp := stop_T) (V := 14) (Lf := 11) (p0 := 0) (p1 := 2) (p2 := 14) (p3 := 15) (by decide +kernel) (by decide +kernel) stop_B (by change ZN true stop_R stop_T 11; exact stop_L) (by decide) ZqL h hlt

end PEqualNP.Outside.V_meta_127910__k14_aux

theorem PEqualNP.Outside.V_meta_127910__k14 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216181103871868979 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18216181103871868979 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127910__k14_aux.upper, PEqualNP.Outside.V_meta_127910__k14_aux.lower⟩
