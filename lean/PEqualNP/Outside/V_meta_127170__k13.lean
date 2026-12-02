import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127170__k13_aux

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
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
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
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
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
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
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
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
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
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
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
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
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
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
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
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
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
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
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
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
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
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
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
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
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
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def permN (_l : List Nat) (v : Nat) : Nat := v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b := by
  intro l hl a b h
  exact h
def symOK (_T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && l.isEmpty
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  rw [show (s.map (permN l)) = s from List.map_id s] at h
  exact h
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Empty
abbrev KwM := Empty
def mkKwM (q : KwD) : KwM := q
def kwOK (_T : Nat) (_q : KwD) : Bool := false
def kwFast (_l : List Nat) (_q : KwM) : Bool := false
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  cases q
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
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
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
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
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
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
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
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
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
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
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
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
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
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
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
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
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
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
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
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
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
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
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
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
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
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
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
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
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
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
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)

def LiveM (T : Sig) : Nat → Nat → Nat → Finset Sig → Prop
  | 0, _, _, S => S = {T} ∧ proper T
  | n + 1, k, m, S => (S = {T} ∧ proper T) ∨
      (∃ (U : Finset Sig) (a b : Sig) (d : Nat), d < 2 ∧ 0 < k ∧ S = insert a (insert b U) ∧ proper a ∧ proper b ∧
        a ≠ b ∧ bin d a b ∉ insert a (insert b U) ∧ LiveM T n (k - 1) m (insert (bin d a b) U)) ∨
      (∃ (U : Finset Sig) (a : Sig), 0 < m ∧ S = insert a U ∧ proper a ∧ neg a ∉ insert a U ∧
        LiveM T n k (m - 1) (insert (neg a) U))
theorem LiveM.ind {T : Sig} {motive : Nat → Nat → Finset Sig → Prop}
    (stop : ∀ k m, proper T → motive k m {T})
    (two : ∀ {k m U a b d}, d < 2 → 0 < k → proper a → proper b → a ≠ b → bin d a b ∉ insert a (insert b U) →
      motive (k - 1) m (insert (bin d a b) U) → motive k m (insert a (insert b U)))
    (one : ∀ {k m U a}, 0 < m → proper a → neg a ∉ insert a U → motive k (m - 1) (insert (neg a) U) →
      motive k m (insert a U)) :
    ∀ {n k m S}, LiveM T n k m S → motive k m S := by
  intro n
  induction n with
  | zero => intro k m S h; obtain ⟨rfl, hp⟩ := h; exact stop k m hp
  | succ n ih =>
    intro k m S h
    rcases h with ⟨rfl, hp⟩ | ⟨U, a, b, d, hd, hk, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm, rfl, ha, hf, t⟩
    · exact stop k m hp
    · exact two hd hk ha hb hab hf (ih t)
    · exact one hm ha hf (ih t)
theorem LiveM.stop' {T : Sig} (n k m : Nat) (hp : proper T) : LiveM T n k m {T} := by
  cases n
  · exact ⟨rfl, hp⟩
  · exact Or.inl ⟨rfl, hp⟩
theorem LiveM.two' {T : Sig} {n k m U a b d} (hd : d < 2) (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hf : bin d a b ∉ insert a (insert b U)) (t : LiveM T n k m (insert (bin d a b) U)) :
    LiveM T (n + 1) (k + 1) m (insert a (insert b U)) :=
  Or.inr (Or.inl ⟨U, a, b, d, hd, Nat.succ_pos _, rfl, ha, hb, hab, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
theorem LiveM.one' {T : Sig} {n k m U a} (ha : proper a) (hf : neg a ∉ insert a U)
    (t : LiveM T n k m (insert (neg a) U)) : LiveM T (n + 1) k (m + 1) (insert a U) :=
  Or.inr (Or.inr ⟨U, a, Nat.succ_pos _, rfl, ha, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
theorem LiveM.mono {T : Sig} : ∀ {n k m S}, LiveM T n k m S → ∀ {k' m'}, k ≤ k' → m ≤ m' → LiveM T n k' m' S := by
  intro n
  induction n with
  | zero => intro k m S h k' m' _ _; exact h
  | succ n ih =>
    intro k m S h k' m' hk hm
    rcases h with h | ⟨U, a, b, d, hd, hk0, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm0, rfl, ha, hf, t⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨U, a, b, d, hd, by omega, rfl, ha, hb, hab, hf, ih t (by omega) hm⟩)
    · exact Or.inr (Or.inr ⟨U, a, by omega, rfl, ha, hf, ih t hk (by omega)⟩)
theorem LiveM.proper_mem {T : Sig} {n k m S} (h : LiveM T n k m S) : ∀ x ∈ S, proper x := by
  refine LiveM.ind (motive := fun _ _ S => ∀ x ∈ S, proper x) ?_ ?_ ?_ h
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
theorem LiveM.size {T : Sig} {n k m S} (h : LiveM T n k m S) : S.card ≤ k + 1 := by
  refine LiveM.ind (motive := fun k _ S => S.card ≤ k + 1) ?_ ?_ ?_ h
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
theorem LiveM.diff {T : Sig} {n k m S} (h : LiveM T n k m S) :
    ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a := by
  refine LiveM.ind (motive := fun _ _ S => ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a) ?_ ?_ ?_ h
  · intro _ _ _ r s hd; exact ⟨T, Finset.mem_singleton_self _, hd⟩
  · intro k m U a b d _ _ _ _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · by_cases ea : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), fun eb => hne ?_⟩
        rw [bit_bin, bit_bin, ea, eb]
      · exact ⟨a, Finset.mem_insert_self _ _, ea⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv), hne⟩
  · intro k m U a _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · refine ⟨a, Finset.mem_insert_self _ _, fun e => hne ?_⟩
      rw [bit_neg, bit_neg, e]
    · exact ⟨v, Finset.mem_insert_of_mem hv, hne⟩
def LeS (S : Finset Sig) (r s : Row) : Prop := ∀ e ∈ S, bit r e = true → bit s e = true
theorem LeS_two {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2) {r s : Row}
    (h : LeS (insert a (insert b U)) r s) : LeS (insert (bin d a b) U) r s := by
  intro e he hr
  rcases Finset.mem_insert.mp he with rfl | he
  · have ha := h a (Finset.mem_insert_self _ _)
    have hb := h b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    rw [bit_bin] at hr ⊢
    have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl
    · simp only [ite_true, Bool.and_eq_true] at hr ⊢; exact ⟨ha hr.1, hb hr.2⟩
    · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true] at hr ⊢
      exact hr.imp ha hb
  · exact h e (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he)) hr
theorem LiveM.markov {T : Sig} {n k m S} (h : LiveM T n k m S) :
    (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False) := by
  refine LiveM.ind (motive := fun _ m S => (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False)) ?_ ?_ ?_ h
  · intro _ _ _
    refine ⟨fun _ r s hl hr => hl T (Finset.mem_singleton_self _) hr, ?_⟩
    intro _ r1 r2 _ _ h12 _ _ t1 t2 _ _
    rw [h12 T (Finset.mem_singleton_self _) t1] at t2; exact Bool.noConfusion t2
  · intro k m U a b d hd _ _ _ _ _ ih
    exact ⟨fun hm r s hl => ih.1 hm r s (LeS_two hd hl),
      fun hm r1 r2 r3 r4 h12 h23 h34 => ih.2 hm r1 r2 r3 r4 (LeS_two hd h12) (LeS_two hd h23) (LeS_two hd h34)⟩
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
        · rw [bit_neg, e2]; rfl
        · exact sub h12 e he hr
      have := mono r1 r2 l t1; rw [t2] at this; exact Bool.noConfusion this
    · have e3 : bit r3 a = true := ha h23 e2
      have l : LeS (insert (neg a) U) r3 r4 := by
        intro e he hr
        rcases Finset.mem_insert.mp he with rfl | he
        · rw [bit_neg, e3] at hr; exact Bool.noConfusion hr
        · exact sub h34 e he hr
      have := mono r3 r4 l t3; rw [t4] at this; exact Bool.noConfusion this

noncomputable def fmass (f : Row → Row) (S : Finset Sig) : Nat := ∑ s ∈ S, cost (restrictRows f (observe s))
theorem fmass_insert_le (f : Row → Row) (x : Sig) (V : Finset Sig) :
    fmass f (insert x V) ≤ cost (restrictRows f (observe x)) + fmass f V := by
  classical
  by_cases hx : x ∈ V
  · rw [Finset.insert_eq_of_mem hx]; omega
  · unfold fmass; rw [Finset.sum_insert hx]
theorem fmass_insert (f : Row → Row) {x : Sig} {V : Finset Sig} (hx : x ∉ V) :
    fmass f (insert x V) = cost (restrictRows f (observe x)) + fmass f V := by
  classical
  unfold fmass; rw [Finset.sum_insert hx]
theorem restrict_obs_neg (f : Row → Row) (a : Sig) :
    restrictRows f (observe (neg a)) = inv (restrictRows f (observe a)) := by
  rw [obs_neg]; rfl
theorem LiveM.contract {T : Sig} {n k m S} (h : LiveM T n k m S) (f : Row → Row)
    (nc : ¬Constant (restrictRows f (observe T))) :
    ∀ {roots : List (Wire Row)} {p bank}, Reach true roots p bank →
      (∀ s ∈ S, Available true bank (restrictRows f (observe s))) →
      ∃ q next, Reach true roots q next ∧ Available true next (restrictRows f (observe T)) ∧ q + fmass f S ≤ p + k := by
  refine LiveM.ind (motive := fun k _ S => ∀ {roots : List (Wire Row)} {p bank}, Reach true roots p bank →
      (∀ s ∈ S, Available true bank (restrictRows f (observe s))) →
      ∃ q next, Reach true roots q next ∧ Available true next (restrictRows f (observe T)) ∧ q + fmass f S ≤ p + k) ?_ ?_ ?_ h
  · intro k _ _ roots p bank hp hs
    refine ⟨p, bank, hp, hs T (Finset.mem_singleton_self _), ?_⟩
    unfold fmass; rw [Finset.sum_singleton]; simp only [cost, nc, ite_false]; omega
  · intro k m U a b d hd hk _ _ _ hf ih roots p bank hp hs
    have ha := hs a (Finset.mem_insert_self _ _)
    have hb := hs b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨q1, n1, r1, hz, inc, le1⟩ := extend_comb roots d (Or.inl hd) hp ha hb
    rw [← restrict_comb, ← obs_bin] at hz le1
    have hs' : ∀ s ∈ insert (bin d a b) U, Available true n1 (restrictRows f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hz
      · exact inc _ (hs s (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm)))
    obtain ⟨q, nx, r2, hT, le2⟩ := ih r1 hs'
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [fmass_insert f hu] at le2
    have m1 := fmass_insert_le f a (insert b U)
    have m2 := fmass_insert_le f b U
    exact ⟨q, nx, r2, hT, by omega⟩
  · intro k m U a _ _ hf ih roots p bank hp hs
    have hs' : ∀ s ∈ insert (neg a) U, Available true bank (restrictRows f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · rw [restrict_obs_neg]; exact avail_inv rfl (hs a (Finset.mem_insert_self _ _))
      · exact hs s (Finset.mem_insert_of_mem hm)
    obtain ⟨q, nx, r2, hT, le2⟩ := ih hp hs'
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [fmass_insert f hu, restrict_obs_neg, cost_inv] at le2
    have m1 := fmass_insert_le f a U
    exact ⟨q, nx, r2, hT, by omega⟩

def rawOK (T Tp : Nat) : Bool := Nat.blt T (2 ^ 64) && (Nat.beq T Tp || Nat.beq T (Nat.xor Tp full))
theorem W_xor_full {x : Nat} : W (Nat.xor x full) = neg (W x) := by
  apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W, tb_xor]
  have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
  rw [hfr]; cases x.testBit r.val <;> rfl
theorem rawOK_W {T Tp : Nat} (h : rawOK T Tp = true) : W T = W Tp ∨ W T = neg (W Tp) := by
  simp only [rawOK, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with e | e
  · exact Or.inl (by rw [Nat.eq_of_beq_eq_true e])
  · exact Or.inr (by rw [Nat.eq_of_beq_eq_true e, W_xor_full])
theorem avail_raw {T Tp : Nat} (h : rawOK T Tp = true) (f : Row → Row) {bank : List (Wire Row)}
    (ha : Available true bank (restrictRows f (observe (W T)))) : Available true bank (restrictRows f (observe (W Tp))) := by
  rcases rawOK_W h with e | e
  · rwa [← e]
  · rw [e, restrict_obs_neg] at ha
    have := avail_inv rfl ha; rwa [inv_inv'] at this
theorem nc_raw {T Tp : Nat} (h : rawOK T Tp = true) (f : Row → Row)
    (nc : ¬Constant (restrictRows f (observe (W Tp)))) : ¬Constant (restrictRows f (observe (W T))) := by
  rcases rawOK_W h with e | e
  · rwa [e]
  · rw [e, restrict_obs_neg]; intro hc; exact nc (inv_inv' (restrictRows f (observe (W Tp))) ▸ inv_constant hc)

def cutState (k : Nat) (l : List Nat) (c : CutV) : Bool :=
  match cutRest true c.1 c.2.2.2 l 0 with
  | none => false
  | some s0 => Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s0)
theorem fmass_list (f : Row → Row) {l : List Nat} (nd : (l.map W).Nodup) :
    fmass f (l.map W).toFinset = mass (l.map (RF f)) := by
  classical
  unfold fmass mass
  rw [List.sum_toFinset _ nd, List.map_map, List.map_map]
  rfl
theorem stateCut {R : List Nat} {T Tp k : Nat} {l : List Nat} {c : CutV} (hc : CutP true R Tp c) (hr : rawOK T Tp = true)
    (nd : (l.map W).Nodup) (h : cutState k l c = true) : ∀ n m, ¬LiveM (W T) n k m (l.map W).toFinset := by
  intro n m run
  obtain ⟨f, roots, bank, dom, nc, hreach, hP, lo⟩ := hc
  unfold cutState at h
  cases hr0 : cutRest true c.1 c.2.2.2 l 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h
    simp only [Nat.blt_eq, Nat.add_eq] at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP l 0 s0 hr0
    have hs : ∀ s ∈ (l.map W).toFinset, Available true bank (restrictRows f (observe s)) := by
      intro s hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      exact h1 x hx
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract f (nc_raw hr f nc) hreach hs
    have hb := lo q nx r2 (avail_raw hr f hT)
    rw [fmass_list f nd] at le2
    have := sumc_ok dom l
    omega

def tbP (w r : Nat) : Bool := tbMask w (Nat.pow 2 r)
theorem tbP_eq (w r : Nat) : tbP w r = w.testBit r := tbMask_pow2 w r
def pairK (T m p q : Nat) (l : List Nat) : Bool :=
  Nat.blt p 64 && Nat.blt q 64 && tbP T p && !(tbP T q) &&
  l.all (fun e => bif Nat.beq m 0 then (!(tbP e p) || tbP e q) else (tbP e p == tbP e q))
theorem pairK_ok {T k m p q : Nat} {l : List Nat} (h : pairK T m p q l = true) :
    ∀ n, ¬LiveM (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [pairK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', List.all_eq_true, tbP_eq] at h
  obtain ⟨⟨⟨⟨hp, hq⟩, tp⟩, tq⟩, hl⟩ := h
  let r : Row := ⟨p, hp⟩
  let s : Row := ⟨q, hq⟩
  have tr : bit r (W T) = true := (bit_W r T).trans tp
  have ts : bit s (W T) = false := (bit_W s T).trans tq
  cases hm : Nat.beq m 0
  · obtain ⟨v, hv, hne⟩ := run.diff r s (by rw [tr, ts]; exact Bool.noConfusion)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have c := hl x hx
    simp only [hm, Bool.cond_false, beq_iff_eq] at c
    exact hne (by rw [bit_W, bit_W]; exact c)
  · have lr : LeS (l.map W).toFinset r s := by
      intro e he hre
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      have c := hl x hx
      simp only [hm, Bool.cond_true, Bool.or_eq_true, Bool.not_eq_true'] at c
      rw [bit_W] at hre ⊢
      rcases c with c | c
      · change x.testBit p = true at hre; rw [c] at hre; exact Bool.noConfusion hre
      · exact c
    have := (run.markov).1 (Nat.eq_of_beq_eq_true hm) r s lr tr
    rw [ts] at this; exact Bool.noConfusion this
def chainK (T m c : Nat) (l : List Nat) : Bool :=
  let r1 := c % 64
  let r2 := c / 64 % 64
  let r3 := c / 4096 % 64
  let r4 := c / 262144 % 64
  Nat.ble m 1 && tbP T r1 && !(tbP T r2) && tbP T r3 && !(tbP T r4) &&
  l.all (fun e => (!(tbP e r1) || tbP e r2) && (!(tbP e r2) || tbP e r3) && (!(tbP e r3) || tbP e r4))
theorem chainK_ok {T k m c : Nat} {l : List Nat} (h : chainK T m c l = true) :
    ∀ n, ¬LiveM (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [chainK, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', List.all_eq_true, tbP_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hm, t1⟩, t2⟩, t3⟩, t4⟩, hl⟩ := h
  have l64 : ∀ x, x % 64 < 64 := fun x => Nat.mod_lt _ (by omega)
  let r1 : Row := ⟨c % 64, l64 _⟩
  let r2 : Row := ⟨c / 64 % 64, l64 _⟩
  let r3 : Row := ⟨c / 4096 % 64, l64 _⟩
  let r4 : Row := ⟨c / 262144 % 64, l64 _⟩
  have le : ∀ (i j : Row), (∀ x ∈ l, x.testBit i.val = true → x.testBit j.val = true) → LeS (l.map W).toFinset i j := by
    intro i j hij e he hre
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    rw [bit_W] at hre ⊢; exact hij x hx hre
  have imp : ∀ {a b : Bool}, (a = false ∨ b = true) → a = true → b = true := by
    intro a b h ha; rcases h with h | h
    · rw [ha] at h; exact Bool.noConfusion h
    · exact h
  exact (run.markov).2 hm r1 r2 r3 r4
    (le r1 r2 fun x hx => imp (hl x hx).1.1) (le r2 r3 fun x hx => imp (hl x hx).1.2) (le r3 r4 fun x hx => imp (hl x hx).2)
    ((bit_W _ _).trans t1) ((bit_W _ _).trans t2) ((bit_W _ _).trans t3) ((bit_W _ _).trans t4)

def delN (w : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => bif Nat.beq x w then xs else x :: delN w xs
def twoKids (s : List Nat) (k m a b : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  [0, 1].flatMap fun o =>
    let z := nb o a b
    bif Nat.beq z 0 || Nat.beq z full || mem1 z s then [] else
    [true, false].flatMap fun ka => [true, false].map fun kb => (z :: kept ka a (kept kb b rest), k - 1, m)
def notKids (s : List Nat) (k m a : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  let z := Nat.xor a full
  bif mem1 z s then [] else
  [true, false].map fun ka => (z :: kept ka a rest, k, m - 1)
def kidsOf (s : List Nat) (k m : Nat) : List (List Nat × Nat × Nat) :=
  (bif Nat.blt 0 k then s.flatMap (fun a => s.flatMap (fun b =>
      bif Nat.blt a b then twoKids s k m a b (delN b (delN a s)) else [])) else []) ++
  (bif Nat.blt 0 m then s.flatMap (fun a => notKids s k m a (delN a s)) else [])
abbrev EntM := List Nat × Nat × Nat
def hintOKM (T : Nat) (cuts : List CutV) (D : List EntM) (CH : List Nat) (kid : List Nat) (k m h : Nat) : Bool :=
  bif Nat.blt h cuts.length then (match nth cuts h with | some c => cutState k kid c | none => false) else
  let h1 := h - cuts.length
  bif Nat.blt h1 D.length then (match nth D h1 with
    | some e => Nat.ble k e.2.1 && Nat.ble m e.2.2 && Nat.beq e.1.length kid.length && kid.all (fun x => mem1 x e.1)
    | none => false) else
  let h2 := h1 - D.length
  bif Nat.blt h2 4096 then pairK T m (h2 / 64) (h2 % 64) kid else
  match nth CH (h2 - 4096) with
  | some c => chainK T m c kid
  | none => false
def autoK (T : Nat) (CP : List Nat) (kid : List Nat) (m : Nat) : Bool :=
  CP.any (fun c => bif Nat.blt c 4096 then pairK T m (c / 64) (c % 64) kid else chainK T m (c - 4096) kid)
def checkKids (T : Nat) (cuts : List CutV) (D : List EntM) (CH CP : List Nat) : List (List Nat × Nat × Nat) → List Nat → Option (List Nat)
  | [], hs => some hs
  | (kid, k, m) :: ks, hs =>
    bif Nat.blt (k + 1) kid.length || autoK T CP kid m then checkKids T cuts D CH CP ks hs else
    match hs with
    | [] => none
    | h :: hs' => bif hintOKM T cuts D CH kid k m h then checkKids T cuts D CH CP ks hs' else none
def stOKM (T : Nat) (cuts : List CutV) (D : List EntM) (CH CP : List Nat) (e : EntM) (hs : List Nat) : Option (List Nat) :=
  bif asc e.1 && !(mem1 T e.1) then checkKids T cuts D CH CP (kidsOf e.1 e.2.1 e.2.2) hs else none
def loopM (T : Nat) (cuts : List CutV) (D : List EntM) (CH CP : List Nat) : List EntM → List Nat → Bool
  | [], _ => true
  | e :: es, hs => match stOKM T cuts D CH CP e hs with
    | none => false
    | some hs' => loopM T cuts D CH CP es hs'

def decSt (WS : List (List Nat)) (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, c => bif Nat.beq c 0 then [] else get16D WS (c % B - 1) :: decSt WS B f (c / B)
def decD (WS : List (List Nat)) (B t : Nat) (cs : List Nat) : List EntM :=
  cs.map (fun c => (decSt WS B 16 (c / 4), t - c % 4, c % 4))
def DeadN (T : Nat) (e : EntM) : Prop := ∀ n, ¬LiveM (W T) n e.2.1 e.2.2 (e.1.map W).toFinset
def LevelM (T : Nat) (D : List EntM) : Prop := ∀ e ∈ D, DeadN T e
theorem LevelM_nil (T : Nat) : LevelM T [] := fun _ h => by cases h
theorem LevelM_append {T D1 D2} (h1 : LevelM T D1) (h2 : LevelM T D2) : LevelM T (D1 ++ D2) := by
  intro e he; rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact h2 e h
theorem checkKids_ok {T cuts D CH CP} : ∀ (ks : List (List Nat × Nat × Nat)) (hs r : List Nat),
    checkKids T cuts D CH CP ks hs = some r → ∀ x ∈ ks, (Nat.blt (x.2.1 + 1) x.1.length || autoK T CP x.1 x.2.2) = true ∨
      ∃ h, hintOKM T cuts D CH x.1 x.2.1 x.2.2 h = true
  | [], _, _, _ => fun _ hx => by cases hx
  | (kid, k, m) :: ks, hs, r, hc => by
    intro x hx
    unfold checkKids at hc
    cases he : (Nat.blt (k + 1) kid.length || autoK T CP kid m)
    · rw [he] at hc; simp only [Bool.cond_false] at hc
      cases hs with
      | nil => cases hc
      | cons h hs' =>
        simp only at hc
        cases hh : hintOKM T cuts D CH kid k m h
        · rw [hh] at hc; cases hc
        · rw [hh] at hc; simp only [Bool.cond_true] at hc
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inr ⟨h, hh⟩
          · exact checkKids_ok ks hs' r hc x hx
    · rw [he] at hc; simp only [Bool.cond_true] at hc
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl he
      · exact checkKids_ok ks hs r hc x hx
theorem kid_dead {R : List Nat} {Tp T : Nat} {cuts : List CutV} {D : List EntM} {CH CP : List Nat}
    (hraw : rawOK T Tp = true) (hcuts : ∀ x ∈ cuts, CutP true R Tp x) (hD : LevelM T D)
    {kid : List Nat} {k m : Nat} (nd : (kid.map W).Nodup)
    (h : (Nat.blt (k + 1) kid.length || autoK T CP kid m) = true ∨ ∃ h, hintOKM T cuts D CH kid k m h = true) :
    ∀ n, ¬LiveM (W T) n k m (kid.map W).toFinset := by
  intro n run
  rcases h with h | ⟨hh, h⟩
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · have := run.size
      rw [List.toFinset_card_of_nodup nd, List.length_map] at this
      simp only [Nat.blt_eq] at h; omega
    · obtain ⟨c, _, hc⟩ := List.any_eq_true.mp h
      cases hb : Nat.blt c 4096
      · rw [hb] at hc; exact chainK_ok hc n run
      · rw [hb] at hc; exact pairK_ok hc n run
  unfold hintOKM at h
  cases hb : Nat.blt hh cuts.length
  · rw [hb] at h; simp only [Bool.cond_false] at h
    cases hb1 : Nat.blt (hh - cuts.length) D.length
    · rw [hb1] at h; simp only [Bool.cond_false] at h
      cases hb2 : Nat.blt (hh - cuts.length - D.length) 4096
      · rw [hb2] at h; simp only [Bool.cond_false] at h
        cases hn : nth CH (hh - cuts.length - D.length - 4096) with
        | none => rw [hn] at h; exact Bool.noConfusion h
        | some c => rw [hn] at h; exact chainK_ok h n run
      · rw [hb2] at h; simp only [Bool.cond_true] at h
        exact pairK_ok h n run
    · rw [hb1] at h; simp only [Bool.cond_true] at h
      cases hn : nth D (hh - cuts.length) with
      | none => rw [hn] at h; exact Bool.noConfusion h
      | some e =>
        rw [hn] at h
        simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨hk, hm⟩, hl⟩, hsub⟩ := h
        have de := hD e (nth_mem hn)
        have sub : (kid.map W).toFinset ⊆ (e.1.map W).toFinset := by
          intro v hv
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          have := hsub x hx
          simp only [mem1, List.any_eq_true] at this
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
      exact stateCut (hcuts c (nth_mem hn)) hraw nd h n m run

theorem delN_map {w : Nat} (hw : w < 2 ^ 64) : ∀ (l : List Nat), (∀ x ∈ l, x < 2 ^ 64) →
    (delN w l).map W = (l.map W).erase (W w)
  | [], _ => rfl
  | x :: xs, h => by
    have ih := delN_map hw xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases e : x = w
    · subst e; simp only [delN, Nat.beq_refl, Bool.cond_true, List.map_cons, List.erase_cons_head]
    · have ne : W x ≠ W w := fun h' => e (W_inj (h x (List.mem_cons_self ..)) hw h')
      simp only [delN, nbeq e, Bool.cond_false, List.map_cons]
      rw [List.erase_cons_tail (by simpa only [beq_iff_eq] using ne), ih]
theorem delN_sub (w : Nat) : ∀ (l : List Nat), ∀ x ∈ delN w l, x ∈ l
  | [], _, h => by cases h
  | y :: ys, x, h => by
    unfold delN at h
    cases hb : Nat.beq y w
    · rw [hb] at h; simp only [Bool.cond_false] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (delN_sub w ys x h)
    · rw [hb] at h; simp only [Bool.cond_true] at h
      exact List.mem_cons_of_mem _ h
theorem bin_comm2 {d : Nat} (hd : d < 2) (a b : Sig) : bin d a b = bin d b a := by
  have : d = 0 ∨ d = 1 := by omega
  rcases this with rfl | rfl
  · simp only [bin, ite_true, BitVec.and_comm]
  · simp only [bin, Nat.reduceEqDiff, ite_false, ite_true, BitVec.or_comm]
theorem mem1_of {z : Nat} {s : List Nat} (h : z ∈ s) : mem1 z s = true :=
  List.any_eq_true.mpr ⟨z, h, Nat.beq_refl z⟩
theorem kept_ins (X : Sig) (U : Finset Sig) :
    (if decide (X ∈ U) then insert X (U.erase X) else U.erase X) = U := by
  by_cases h : X ∈ U
  · simp only [decide_eq_true h, ite_true, Finset.insert_erase h]
  · simp only [decide_eq_false h, Bool.false_eq_true, ite_false, Finset.erase_eq_of_notMem h]
theorem not_mem1 {z : Nat} {s : List Nat} (h : W z ∉ (s.map W).toFinset) : mem1 z s = false := by
  cases hm1 : mem1 z s
  · rfl
  · obtain ⟨w, hw, ew⟩ := List.any_eq_true.mp hm1
    exact absurd (List.mem_toFinset.mpr (List.mem_map_of_mem hw)) (by rw [Nat.eq_of_beq_eq_true ew]; exact h)

theorem state_dead {R : List Nat} {Tp T : Nat} {cuts : List CutV} {D : List EntM} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : rawOK T Tp = true) (hcuts : ∀ x ∈ cuts, CutP true R Tp x) (hD : LevelM T D)
    {e : EntM} {hs r : List Nat} (h : stOKM T cuts D CH CP e hs = some r) : DeadN T e := by
  classical
  obtain ⟨s, k, m⟩ := e
  unfold stOKM at h
  cases hst : (asc s && !(mem1 T s))
  · rw [hst] at h; cases h
  rw [hst] at h; simp only [Bool.cond_true] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hst
  obtain ⟨hasc, hTs⟩ := hst
  obtain ⟨snd, swnd⟩ := asc_nodup hasc
  have s64 := (asc_ok hasc).2
  have allk := checkKids_ok _ hs r h
  have memS : ∀ {A : Sig}, A ∈ (s.map W).toFinset → ∃ a ∈ s, W a = A := by
    intro A hA; exact List.mem_map.mp (List.mem_toFinset.mp hA)
  have kill : ∀ x ∈ kidsOf s k m, (x.1.map W).Nodup → ∀ n, ¬LiveM (W T) n x.2.1 x.2.2 (x.1.map W).toFinset :=
    fun x hx nd => kid_dead hraw hcuts hD nd (allk x hx)
  have s64' : ∀ x ∈ s, x < 2 ^ 64 := s64
  intro n run
  cases n with
  | zero =>
    obtain ⟨eq, _⟩ := run
    have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [W_inj (s64 a ha) hT ea] at ha
    rw [mem1_of ha] at hTs; exact Bool.noConfusion hTs
  | succ n =>
  rcases run with ⟨eq, _⟩ | ⟨U, A, B, d, hd, hk, hS, hA, hB, hAB, hf, tail⟩ | ⟨U, A, hm, hS, hA, hf, tail⟩
  · have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [W_inj (s64 a ha) hT ea] at ha
    rw [mem1_of ha] at hTs; exact Bool.noConfusion hTs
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
        rw [W_nb]; rcases hcase with ⟨ex, ey⟩ | ⟨ex, ey⟩
        · rw [ex, ey]
        · rw [ex, ey, bin_comm2 hd]
      have hf' : W (nb d x y) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
      let rest := delN y (delN x s)
      let ka := decide (W x ∈ U)
      let kb := decide (W y ∈ U)
      let kid : List Nat × Nat × Nat := (nb d x y :: kept ka x (kept kb y rest), k - 1, m)
      have rest_map : rest.map W = ((s.map W).erase (W x)).erase (W y) := by
        have h1 := delN_map (s64 x hx) s s64'
        have h2 := delN_map (s64 y hy) (delN x s) (fun t ht => s64 t (delN_sub _ _ t ht))
        rw [h1] at h2; exact h2
      have kmem : kid ∈ kidsOf s k m := by
        unfold kidsOf
        apply List.mem_append_left
        rw [Nat.blt_eq.mpr hk]; simp only [Bool.cond_true]
        refine List.mem_flatMap.mpr ⟨x, hx, List.mem_flatMap.mpr ⟨y, hy, ?_⟩⟩
        rw [Nat.blt_eq.mpr hxy]; simp only [Bool.cond_true]
        unfold twoKids
        refine List.mem_flatMap.mpr ⟨d, by have : d = 0 ∨ d = 1 := by omega
                                           rcases this with rfl | rfl <;> simp, ?_⟩
        have c1 : (Nat.beq (nb d x y) 0 || Nat.beq (nb d x y) full || mem1 (nb d x y) s) = false := by
          simp only [Bool.or_eq_false_iff]
          exact ⟨⟨nbeq fun e => zp.1 (by rw [Zeq, e]; rfl), nbeq fun e => zp.2 (by rw [Zeq, e, W_full])⟩, not_mem1 hf'⟩
        dsimp only; rw [c1]; simp only [Bool.cond_false]
        exact List.mem_flatMap.mpr ⟨ka, by cases ka <;> simp, List.mem_map.mpr ⟨kb, by cases kb <;> simp, rfl⟩⟩
      have kmap : kid.1.map W = W (nb d x y) :: kept ka (W x) (kept kb (W y) (((s.map W).erase (W x)).erase (W y))) := by
        simp only [kid, List.map_cons, map_kept, ← rest_map]
      have restS : (((s.map W).erase (W x)).erase (W y)).toFinset = (U.erase (W x)).erase (W y) := by
        rw [erase_fin (swnd.erase _), erase_fin swnd, Seq]
        ext j; simp only [Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
               fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
      have hxy' : W x ≠ W y := fun e => (Nat.ne_of_lt hxy) (W_inj (s64 x hx) (s64 y hy) e)
      have kfin : (kid.1.map W).toFinset = insert (bin d (W a) (W b)) U := by
        rw [kmap, List.toFinset_cons, kept_fin, kept_fin, restS, Zeq]
        congr 1
        exact kept_insert_erase (W x) (W y) U
      have rnd : (((s.map W).erase (W x)).erase (W y)).Nodup := (swnd.erase _).erase _
      have xr : W x ∉ ((s.map W).erase (W x)).erase (W y) := fun h => swnd.not_mem_erase (List.mem_of_mem_erase h)
      have yr : W y ∉ ((s.map W).erase (W x)).erase (W y) := (swnd.erase _).not_mem_erase
      have nd : (kid.1.map W).Nodup := by
        rw [kmap]
        refine List.nodup_cons.mpr ⟨?_, kept_nd ka _ _ (kept_nd kb _ _ rnd yr) ?_⟩
        · intro hz
          apply hf'
          apply List.mem_toFinset.mpr
          rcases mem_kept hz with e | hz
          · rw [e]; exact List.mem_map_of_mem hx
          rcases mem_kept hz with e | hz
          · rw [e]; exact List.mem_map_of_mem hy
          · exact List.mem_of_mem_erase (List.mem_of_mem_erase hz)
        · intro hz; rcases mem_kept hz with e | hz
          · exact hxy' e
          · exact xr hz
      exact kill kid kmem nd n (kfin ▸ tail)
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · exact key a b ha hb hlt (Or.inl ⟨rfl, rfl⟩)
    · exact key b a hb ha hlt (Or.inr ⟨rfl, rfl⟩)
  · obtain ⟨a, ha, rfl⟩ := memS (hS ▸ Finset.mem_insert_self _ _)
    have Zeq : neg (W a) = W (Nat.xor a full) := W_xor_full.symm
    have hf' : W (Nat.xor a full) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
    let rest := delN a s
    let ka := decide (W a ∈ U)
    let kid : List Nat × Nat × Nat := (Nat.xor a full :: kept ka a rest, k, m - 1)
    have rest_map : rest.map W = (s.map W).erase (W a) := delN_map (s64 a ha) s s64'
    have kmem : kid ∈ kidsOf s k m := by
      unfold kidsOf
      apply List.mem_append_right
      rw [Nat.blt_eq.mpr hm]; simp only [Bool.cond_true]
      refine List.mem_flatMap.mpr ⟨a, ha, ?_⟩
      unfold notKids
      dsimp only; rw [not_mem1 hf']; simp only [Bool.cond_false]
      exact List.mem_map.mpr ⟨ka, by cases ka <;> simp, rfl⟩
    have kmap : kid.1.map W = W (Nat.xor a full) :: kept ka (W a) ((s.map W).erase (W a)) := by
      simp only [kid, List.map_cons, map_kept, ← rest_map]
    have kfin : (kid.1.map W).toFinset = insert (neg (W a)) U := by
      rw [kmap, List.toFinset_cons, kept_fin, erase_fin swnd, hS, Zeq]
      congr 1
      rw [Finset.erase_insert_eq_erase]
      exact kept_ins (W a) U
    have nd : (kid.1.map W).Nodup := by
      rw [kmap]
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka _ _ (swnd.erase _) swnd.not_mem_erase⟩
      intro hz
      apply hf'
      apply List.mem_toFinset.mpr
      rcases mem_kept hz with e | hz
      · rw [e]; exact List.mem_map_of_mem ha
      · exact List.mem_of_mem_erase hz
    exact kill kid kmem nd n (kfin ▸ tail)
theorem loopM_ok {R : List Nat} {Tp T : Nat} {cuts : List CutV} {D : List EntM} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : rawOK T Tp = true) (hcuts : ∀ x ∈ cuts, CutP true R Tp x) (hD : LevelM T D) :
    ∀ (D' : List EntM) (hs : List Nat), loopM T cuts D CH CP D' hs = true → LevelM T D'
  | [], _, _ => LevelM_nil T
  | e :: es, hs, h => by
    unfold loopM at h
    cases hst : stOKM T cuts D CH CP e hs with
    | none => rw [hst] at h; exact Bool.noConfusion h
    | some hs' =>
      rw [hst] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact state_dead hT hraw hcuts hD hst
      · exact loopM_ok hT hraw hcuts hD es hs' h x hx

theorem getD_mem_of {l : List Sig} {i : Nat} {x : Sig} (h : l.getD i zero = x) (hx : x ≠ zero) : x ∈ l := by
  rw [List.getD_eq_getElem?_getD] at h
  cases e : l[i]? with
  | none => rw [e] at h; exact absurd h.symm hx
  | some y => rw [e] at h; simp only [Option.getD_some] at h; rw [← h]; exact List.mem_of_getElem? e
theorem gate_split (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper (gv w g)) (hn : gv w g ∉ w) :
    (isNot g = false ∧ ∃ d a b, d < 2 ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ gv w g = bin d a b) ∨
    (isNot g = true ∧ ∃ a ∈ w, proper a ∧ gv w g = neg a) := by
  cases hg : isNot g
  · left
    refine ⟨rfl, ?_⟩
    have e : w.map (nrm false) = w := by
      conv_rhs => rw [← List.map_id w]
      exact List.map_congr_left (fun a _ => nrm_false a)
    have r := gate_rep false w g h (fun _ => hg)
    rw [e] at r
    rcases r with r | ⟨_, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
    · unfold Repr represented at r; rw [nrm_false] at r
      exact absurd hp (r.resolve_left hn)
    · rw [nrm_false] at eq
      exact ⟨d, a, b, by rcases hd with hd | ⟨hd, _⟩; exact hd; exact Bool.noConfusion hd, ha, hb, pa, pb, hab, eq⟩
  · right
    refine ⟨rfl, ?_⟩
    obtain ⟨o, l⟩ := g
    have ho : o = GateOp.not := by cases o <;> simp only [isNot] at hg <;> first | rfl | exact Bool.noConfusion hg
    subst ho
    cases l with
    | nil => exact absurd hp (by simp only [gv, List.map_nil, List.headD_nil]; exact fun h => h.2 (by decide))
    | cons i l =>
      have hv : gv w ⟨GateOp.not, i :: l⟩ = neg (w.getD i zero) := rfl
      rw [hv] at hp ⊢
      have pa := proper_neg hp
      exact ⟨w.getD i zero, getD_mem_of rfl pa.1, pa, rfl⟩
theorem extractM {T : Sig} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper T) (hout : T ∈ execute gs w) :
    ∃ n S, LiveM T n (gs.countP (fun g => !isNot g)) (gs.countP isNot) S ∧ ∀ a ∈ S, a ∈ w := by
  classical
  induction gs generalizing w with
  | nil => exact ⟨0, {T}, LiveM.stop' 0 _ _ hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨n, S, run, sub⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha)) hout
    have c1 : (g :: gs).countP (fun g => !isNot g) = gs.countP (fun g => !isNot g) + (if isNot g then 0 else 1) := by
      rw [List.countP_cons]; try (cases isNot g <;> simp)
    have c2 : (g :: gs).countP isNot = gs.countP isNot + (if isNot g then 1 else 0) := by
      rw [List.countP_cons]; try (cases isNot g <;> simp)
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
      rcases gate_split w g (legal g (List.mem_cons_self ..)) zp hzw with ⟨hg, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩ | ⟨hg, a, ha, pa, eq⟩
      · rw [hg]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        refine ⟨n + 1, insert a (insert b (S.erase z)), ?_, ?_⟩
        · apply LiveM.two' hd pa pb hab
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
        · apply LiveM.one' pa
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
theorem two_nots_of {T p0 p1 p2 p3 : Nat} (hnm : nm2OK T p0 p1 p2 p3 = true) (C : Circuit)
    (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) : 2 ≤ C.gates.countP isNot := by
  classical
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  have twoNots : 2 ≤ C.gates.countP isNot := by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  exact twoNots
theorem lowerSplit {T Tp V Lf p0 p1 p2 p3 : Nat} {E}
    (hraw : rawOK T Tp = true) (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true) (hf : LowN true [0, 1, 2, 3, 4, 5] Tp Lf) (hV : V ≤ Lf + 3)
    (hroot : LevelM T [([0, 1, 2, 3, 4, 5].map xN, V - 3, 2)])
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have two := two_nots_of hnm C legal correct
  have hsum := countP_split C.gates
  have b := baseOK_ok hB
  have hT64 : T < 2 ^ 64 := by simp only [rawOK, Bool.and_eq_true, Nat.blt_eq] at hraw; exact hraw.1
  have pT : proper (W T) := by
    rcases rawOK_W hraw with e | e
    · rw [e]; exact b.2.2.2.2.2
    · rw [e]; apply proper_neg; rw [neg_neg']; exact b.2.2.2.2.2
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((correct (sample r)).trans (theTable T r).symm)
  obtain ⟨n, S, run, sub⟩ := extractM C.gates theInputs legal pT (getD_mem_of goalEq pT.1)
  have eqS : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha)
      have hd' : bit r (W T) ≠ bit s (W T) := by
        rcases rawOK_W hraw with e | e
        · rwa [e]
        · rw [e, bit_neg, bit_neg]; intro h'; exact hd (by simpa only [Bool.not_inj_iff] using h')
      obtain ⟨v, hv, hne⟩ := run.diff r s hd'
      by_cases veq : v = a
      · exact veq ▸ hv
      · exact absurd (iso v (sub v hv) veq) hne
  rw [eqS] at run
  by_cases m3 : 3 ≤ C.gates.countP isNot
  · have nc : ¬Constant (restrictRows id (observe (W T))) := observe_proper pT
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract id nc (Reach.start (u := true) (roots := theInputs.map observe))
      (fun s hs => Or.inl (List.mem_map_of_mem (List.mem_toFinset.mp hs)))
    have := hf q nx r2 (avail_raw hraw id hT)
    omega
  · have m2 : C.gates.countP isNot = 2 := by omega
    rw [m2] at run
    have run' := run.mono (k' := V - 3) (m' := 2) (by omega) (Nat.le_refl _)
    have e : (([0, 1, 2, 3, 4, 5].map xN).map W).toFinset = theInputs.toFinset := by
      simp only [theInputs, rootsW, List.map_map]; rfl
    exact hroot _ (List.mem_singleton_self _) n (by rw [e]; exact run')
def w0 : Nat := 0xaaaaaaaaaaaaaaaa
def w1 : Nat := 0xffffffff00000000
def w2 : Nat := 0xff00ff00ff00ff00
def w3 : Nat := 0xffffccccffffcccc
def w4 : Nat := 0xfffff0f0fffff0f0
def w5 : Nat := 0xffff0000ffff0000
def w6 : Nat := 0xcccccccccccccccc
def w7 : Nat := 0xf0f0f0f0f0f0f0f0
def w8 : Nat := 0xf0f00000f0f
def w9 : Nat := 0xff00cc00ff00cc00
def w10 : Nat := 0xfffffffffffff0f0
def w11 : Nat := 0xffffffffffffcccc
def w12 : Nat := 0xff00f000ff00f000
def w13 : Nat := 0xaa00aa00aa00aa00
def w14 : Nat := 0xfffffffff0f0f0f0
def w15 : Nat := 0xfffff0f000000000
def w16 : Nat := 13107
def w17 : Nat := 0xf0f0f0f000000000
def w18 : Nat := 3855
def w19 : Nat := 0xffffffffffff0000
def w20 : Nat := 0xf0f0f0f
def w21 : Nat := 0xfffff0f0ffffc0c0
def w22 : Nat := 0xffffffffcccccccc
def w23 : Nat := 0xaaaaa0a0aaaaa0a0
def w24 : Nat := 0xaaaaaaaa00000000
def w25 : Nat := 0xffffffff00000f0f
def w26 : Nat := 0xf0f00003f3f
def w27 : Nat := 0xff00ff00ff00f000
def w28 : Nat := 0xfffffcfcfffffcfc
def w29 : Nat := 0x30300000303
def w30 : Nat := 0xffffc0c0ffffc0c0
def w31 : Nat := 0xff00ff00ff00cc00
def w32 : Nat := 0xaa00a000aa00a000
def w33 : Nat := 0xff00c000ff00c000
def w34 : Nat := 0xffffffffffffc0c0
def w35 : Nat := 0xfcfcfcfcfcfcfcfc
def w36 : Nat := 0xa0a0a0a0a0a0a0a0
def w37 : Nat := 0xaaaa8888aaaa8888
def w38 : Nat := 0xaa008800aa008800
def w39 : Nat := 0xf0f00000000
def w40 : Nat := 0xf0f0f0f0c0c0c0c0
def w41 : Nat := 0xff00fc00ff00fc00
def w42 : Nat := 0xfffff0f0ffff0000
def w43 : Nat := 0xa0a00000a0a
def w44 : Nat := 0xfffffcfc00000000
def w45 : Nat := 0xfffffcfcffffcccc
def w46 : Nat := 0xffffcfcfffffcfcf
def w47 : Nat := 0xf0f0f0f0f0f0c0c0
def w48 : Nat := 16191
def w49 : Nat := 0xaaaa8a8aaaaa8a8a
def w50 : Nat := 0xffffceceffffcece
def w51 : Nat := 0xf0f0f0f0f0f00000
def w52 : Nat := 0xfcfcfcfc00000000
def w53 : Nat := 0xffffffffaaaaa0a0
def w54 : Nat := 0xfffff0f0ccccc0c0
def w55 : Nat := 0xffffcccc00000000
def w56 : Nat := 0xff00f000ff00c000
def w57 : Nat := 0xf0f0c0c0f0f0c0c0
def w58 : Nat := 0xffff0000ffff0f0f
def w59 : Nat := 0xfffffffff0f0c0c0
def w60 : Nat := 0xffffffff00000a0a
def w61 : Nat := 0xfcfcfcfccccccccc
def w62 : Nat := 0x30300003333
def w63 : Nat := 0xaa008a0aaa008a0a
def w64 : Nat := 0xffffa0a0ffffa0a0
def w65 : Nat := 0xcccccfcfcccccfcf
def w66 : Nat := 0xaa00af0faa00af0f
def w67 : Nat := 0xfffffafafffff0f0
def w68 : Nat := 0xaa008f0faa008f0f
def w69 : Nat := 0xfafafafaf0f0f0f0
def w70 : Nat := 0xffff0f0fffff0f0f
def w71 : Nat := 0xff00cf0fff00cf0f
def w72 : Nat := 0xffffcfcfffffcccc
def w73 : Nat := 0xffffeeeeffffcccc
def w74 : Nat := 0xcccccececccccece
def w75 : Nat := 0xf0f0f0f000000f0f
def w76 : Nat := 0xeeeeeeeecccccccc
def w77 : Nat := 0xffffffffa0a0a0a0
def w78 : Nat := 0xaaaaaaaaaaaaa0a0
def w79 : Nat := 0xfffffcfccccccccc
def w80 : Nat := 0xaaaaaaaa00000a0a
def w81 : Nat := 0xffff0a0affff0a0a
def w82 : Nat := 0xff00cf00ff00cf00
def w83 : Nat := 0xfffff0f000000f0f
def w84 : Nat := 0x8888888888888888
def w85 : Nat := 0xa8a8a8a8a8a8a8a8
def w86 : Nat := 0x5555000055550000
def w87 : Nat := 0xa0a0a0a000000000
def w88 : Nat := 0xaaaaaaaa88888888
def w89 : Nat := 0x5f5f5f5f
def w90 : Nat := 0xffffffffff00cc00
def w91 : Nat := 0xffffffffaaaa8888
def w92 : Nat := 0x55555f5f
def w93 : Nat := 0x111100003333
def w94 : Nat := 0xffffccccffffc0c0
def w95 : Nat := 0xff00cc00ff00c000
def w96 : Nat := 0xaaaaaaaaa0a0a0a0
def w97 : Nat := 0xfffffffffcfcfcfc
def w98 : Nat := 0x3030303
def w99 : Nat := 0xff00a000ff00a000
def w100 : Nat := 0x50500000f0f
def w101 : Nat := 0xaaaaafaf00000f0f
def w102 : Nat := 0xeecceecceecceecc
def w103 : Nat := 0xeeeeeeeeeeeeeeee
def w104 : Nat := 0x4444444444444444
def w105 : Nat := 0xf5f5f0f0f5f5f0f0
def w106 : Nat := 0xaaaaaaaaaaaa0000
def w107 : Nat := 0xecececececececec
def w108 : Nat := 0xffffffff0f0f0f0f
def w109 : Nat := 0xaaaaaaaaaaaa8888
def w110 : Nat := 0xffffffffff00f000
def w111 : Nat := 0xfffffffffffffcfc
def w112 : Nat := 771
def w113 : Nat := 0xf0f3f3f
def w114 : Nat := 0xffffffffcccccfcf
def w115 : Nat := 0xf0f0f0f00f0f0f0f
def w116 : Nat := 0xffffffffffffcfcf
def w117 : Nat := 0xaa008800aa00aa22
def w118 : Nat := 0xaa008800aa00bb33
def w119 : Nat := 0xfafafafafafafafa
def w120 : Nat := 0x3333000033330000
def w121 : Nat := 0xffffaa00ffffaa00
def w122 : Nat := 0xaaaaa0a000000000
def w123 : Nat := 0xaaaaa8a8aaaaa8a8
def w124 : Nat := 0xfff0fcf0fff0fcf0
def w125 : Nat := 0xffffccccffffffff
def w126 : Nat := 0xffffffff00000303
def w127 : Nat := 0xaaaa8888aaaaaaaa
def w128 : Nat := 0xfffff0f0fffff3f3
def w129 : Nat := 0xc0c0c0c0c0c0c0c
def w130 : Nat := 0x3300330033003300
def w131 : Nat := 0x5500550055005500
def w132 : Nat := 0x2222222222222222
def w133 : Nat := 0xbbbbaaaabbbbaaaa
def w134 : Nat := 0xf3f3f0f0f3f3f0f0
def w135 : Nat := 0xddddccccddddcccc
def w136 : Nat := 0x5555444455554444
def w137 : Nat := 0xfaf0faf0faf0faf0
def w138 : Nat := 0xffffffffaa00aa00
def w139 : Nat := 0xeeeeececeeeeecec
def w140 : Nat := 0xfafaf8f8fafaf8f8
def w141 : Nat := 0xffffececffffecec
def w142 : Nat := 0xfffffcfcf0f0f0f0
def w143 : Nat := 0xffff0000ffff3333
def w144 : Nat := 0x55557777
def w145 : Nat := 0xffff0f0fffff0000
def w146 : Nat := 0xcccccfcfcccccccc
def w147 : Nat := 0x131300001313
def w148 : Nat := 0x1111131311111313
def w149 : Nat := 0xff00cc00ff00ff00
def w150 : Nat := 0xff00cc00ff00ff33
def w151 : Nat := 0xfffff0f00f0f0f0f
def w152 : Nat := 0x3232323232323232
def w153 : Nat := 0xa0a0a0a0a0a0a0a
def w154 : Nat := 0xf4f4f4f4f4f4f4f4
def w155 : Nat := 0xdddd8888dddd8888
def w156 : Nat := 0xf5f5f4f4f5f5f4f4
def w157 : Nat := 0xa000a000a000a000
def w158 : Nat := 0xaa00aa0000000000
def w159 : Nat := 0xffffaaaaffff0000
def w160 : Nat := 0xa0a0a0a
def w161 : Nat := 0xeeeeeeeeeeeecccc
def w162 : Nat := 0xfafafafafafaf0f0
def w163 : Nat := 0xfcfcfcfcfcfc0000
def w164 : Nat := 0xffffa0a0ffff0000
def w165 : Nat := 0xfffffcfcffff0000
def w166 : Nat := 0xffffffffffffa0a0
def w167 : Nat := 0xccccccccccccffff
def w168 : Nat := 24415
def w169 : Nat := 0xffffffff0a0a0a0a
def w170 : Nat := 0xcccccccccececece
def w171 : Nat := 0xffff0303ffff0303
def w172 : Nat := 0x3030f0f0f0f
def w173 : Nat := 0x1111111111113333
def w174 : Nat := 0xff00fc00ff00cc00
def w175 : Nat := 0xfff0fcf000000000
def w176 : Nat := 0xfffffcf0fffffcf0
def w177 : Nat := 0xffffccccffffcfcf
def w178 : Nat := 0xffffcccc00003333
def w179 : Nat := 0xffffcfcf00000f0f
def w180 : Nat := 0xffffcfcf00000000
def w181 : Nat := 0xf0f0f0f0f0f00f0f
def w182 : Nat := 0xfffff0f0ff00c000
def w183 : Nat := 0xffffe0e0ffffc0c0
def w184 : Nat := 0xfffff0f0aaaa8080
def w185 : Nat := 0xaaaa8888aaaa8a8a
def w186 : Nat := 0xff00cc00ff00cf00
def w187 : Nat := 0xff00cc00ff00cf0f
def w188 : Nat := 0xaaaaa0a0aaaaa2a2
def w189 : Nat := 0xaa008a00aa008a00
def w190 : Nat := 0xaaaaaaaaaaaa8a8a
def w191 : Nat := 0xffffcfcfffffc0c0
def w192 : Nat := 0xaa008800aa008a0a
def w193 : Nat := 0xff00cf0fff00c000

def s0_T : Nat := 7378697629483820646
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ p ∈ s0_Z, SliceProp true s0_R s0_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4]
def s0_QM : List Nat := [1,8]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 5 15 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s0_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s0_d_2 : List (List Nat) := [[w0,w6]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 16384 in
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 1880844493789993498
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (51,3,[0,2],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_Z : List SliceD := [(51,3,[0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_Z_ok : ∀ p ∈ s1_Z, SliceProp true s1_R s1_T p := by
  intro p hp
  simp only [s1_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s1_s_0
set_option maxRecDepth 16384 in
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,8,16]
def s1_QM : List Nat := [1,4,32,64,128]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 31 3 5 32 1057 32767 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s1_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s1_d_3 : List (List Nat) := [[w0,w6,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [480]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 16384 in
theorem s1_n_3 : 1 = s1_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 10995706271387654296
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (240,3,[0,1],true) := mkSlice (w := 4) s2_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_Z : List SliceD := [(240,3,[0,1],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_Z_ok : ∀ p ∈ s2_Z, SliceProp true s2_R s2_T p := by
  intro p hp
  simp only [s2_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s2_s_0
set_option maxRecDepth 16384 in
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[3,4,7],[0,1,2,5,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [8,16,128]
def s2_QM : List Nat := [1,2,4,32,64]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s2_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s2_d_3 : List (List Nat) := [[w0,w6,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [480]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 16384 in
theorem s2_n_3 : 1 = s2_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 3327647950551526958
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ p ∈ s3_Z, SliceProp true s3_R s3_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,4,8,32]
def s3_QM : List Nat := [1,16,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s3_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s3_d_2 : List (List Nat) := [[w0,w6,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
set_option maxRecDepth 16384 in
theorem s3_n_2 : 1 = s3_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 718335101489383928
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (13107,4,[2,0,3],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (21845,4,[2,1,3],false) := mkSlice (w := 0) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_3 : SliceProp true s4_R s4_T (4369,3,[2,3],false) := mkSlice (w := 0) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_4 : SliceProp true s4_R s4_T (3840,3,[0,1],true) := mkSlice (w := 8) s4_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_5 : SliceProp true s4_R s4_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s4_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_6 : SliceProp true s4_R s4_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s4_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_Z : List SliceD := [(13107,4,[2,0,3],false),(21845,4,[2,1,3],false),(3855,4,[0,1,3],false),(4369,3,[2,3],false),(3840,3,[0,1],true),(43690,3,[1,2,3],false),(52428,3,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_Z_ok : ∀ p ∈ s4_Z, SliceProp true s4_R s4_T p := by
  intro p hp
  simp only [s4_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s4_s_0
  · exact s4_s_1
  · exact s4_s_2
  · exact s4_s_3
  · exact s4_s_4
  · exact s4_s_5
  · exact s4_s_6
set_option maxRecDepth 16384 in
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
set_option maxRecDepth 16384 in
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,4,5,6,7,8,11],[0,1,2,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,16,32,64,128,256,2048]
def s4_QM : List Nat := [1,2,4,512,1024,4096,8192,16384,32768]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 7 7 511 7 9 512 18049651735527937 9223372036854775807 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s4_P : List (List Nat) := [[4,3,2,5,6,0,8,7,1,11,14,10,12,13,9]]
set_option maxRecDepth 16384 in
def s4_d_4 : List (List Nat) := [[w152,w6,w7,w119,w2],[0x5454545454545454,w0,w7,w35,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 3) rfl rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 16384 in
theorem s4_n_4 : 2 = s4_d_4.length := rfl
set_option maxRecDepth 16384 in
def s4_d_5 : List (List Nat) := [[w153,w6,w7,w2],[w129,w0,w7,w2],[w130,w0,w6,w7,w2],[w131,w0,w6,w7,w2],[w0,w6,w7,w119,w2],[w0,w6,w7,w35,w2],[w0,w7,w35,w2],[w6,w7,w119,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 2) (nx := s4_x_4) (decHints s4_P 83 [0x3e19e00e13e03e1,0xe13e01e19e00e13e,0xe10e30e00e41e01,0xe12e00e3001e11e0,0x1221e11e03e16e06,0x64413e21e015e06e,0xe073313e25e013e0,385043]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
set_option maxRecDepth 16384 in
theorem s4_n_5 : 8 = s4_d_5.length := rfl
set_option maxRecDepth 16384 in
def s4_d_6 : List (List Nat) := [[w0,w6,w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_6 : LevelN true s4_T 6 s4_d_6 := levelStep_fast (nl := 8) (nx := s4_x_5) (decHints s4_P 23 [0x1b50b008278a92e1,0x1e03b0052652b]) s4_cfg s4_l_5 s4_n_5 rfl (by decide +kernel)
def s4_x_6 := toC16 s4_d_6
set_option maxRecDepth 16384 in
theorem s4_n_6 : 1 = s4_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 7 := lowSearch s4_B s4_l_6 (by decide +kernel)

def s5_T : Nat := 718598984280111608
def s5_R : List Nat := [0,1,2,3,4]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,12,28)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (4294901760,7,[0,1,2,3],false) := mkSlice (w := 16) s5_B s4_B s4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_Z : List SliceD := [(4294901760,7,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_Z_ok : ∀ p ∈ s5_Z, SliceProp true s5_R s5_T p := by
  intro p hp
  simp only [s5_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s5_s_0
set_option maxRecDepth 16384 in
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,4,5,6,7,8,11,12,13,14,15,19,20,21,22,23,24,27],[0,1,2,9,10,16,17,18,25,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,16,32,64,128,256,2048,4096,8192,16384,32768,524288,1048576,2097152,4194304,8388608,16777216,134217728]
def s5_QM : List Nat := [1,2,4,512,1024,65536,131072,262144,33554432,67108864,268435456,536870912,1073741824,2147483648]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s5_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s5_d_7 : List (List Nat) := [[w0,w6,w7,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_7 : LevelN true s5_T 7 s5_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [126944]) s5_cfg (LevelN_nil true s5_T 6) rfl rfl (by decide +kernel)
def s5_x_7 := toC16 s5_d_7
set_option maxRecDepth 16384 in
theorem s5_n_7 : 1 = s5_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 8 := lowSearch s5_B s5_l_7 (by decide +kernel)

def s6_T : Nat := 12442509728149187756
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ p ∈ s6_Z, SliceProp true s6_R s6_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [4,8,32,128]
def s6_QM : List Nat := [1,2,16,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s6_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s6_d_2 : List (List Nat) := [[w0,w6,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_2 : LevelN true s6_T 2 s6_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 1) rfl rfl (by decide +kernel)
def s6_x_2 := toC16 s6_d_2
set_option maxRecDepth 16384 in
theorem s6_n_2 : 1 = s6_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 3 := lowSearch s6_B s6_l_2 (by decide +kernel)

def s7_T : Nat := 10067950591721114552
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (4369,3,[2,3],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (255,3,[0,2,1],false) := mkSlice (w := 0) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (65280,3,[2,1,0],true) := mkSlice (w := 8) s7_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_Z : List SliceD := [(4369,3,[2,3],false),(255,3,[0,2,1],false),(65280,3,[2,1,0],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_Z_ok : ∀ p ∈ s7_Z, SliceProp true s7_R s7_T p := by
  intro p hp
  simp only [s7_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact s7_s_0
  · exact s7_s_1
  · exact s7_s_2
set_option maxRecDepth 16384 in
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[3,4,5,7,8,9,11,15],[0,1,2,6,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [8,16,32,128,256,512,2048,32768]
def s7_QM : List Nat := [1,2,4,64,1024,4096,8192,16384]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 3 3 255 8 8 256 72340172838076673 18446744073709551615 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s7_P : List (List Nat) := [[0,1,2]]
set_option maxRecDepth 16384 in
def s7_d_5 : List (List Nat) := [[w0,w6,w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 6 [0x122108fe0]) s7_cfg (LevelN_nil true s7_T 4) rfl rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 16384 in
theorem s7_n_5 : 1 = s7_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 7318461065330714
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (255,4,[0,1,2],false) := mkSlice (w := 0) s8_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_Z : List SliceD := [(255,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_Z_ok : ∀ p ∈ s8_Z, SliceProp true s8_R s8_T p := by
  intro p hp
  simp only [s8_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s8_s_0
set_option maxRecDepth 16384 in
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,16]
def s8_QM : List Nat := [1,4,32,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 8191 3 13 8192 67117057 549755813887 s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s8_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s8_d_4 : List (List Nat) := [[w0,w6,w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_4 : LevelN true s8_T 4 s8_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [2016]) s8_cfg (LevelN_nil true s8_T 3) rfl rfl (by decide +kernel)
def s8_x_4 := toC16 s8_d_4
set_option maxRecDepth 16384 in
theorem s8_n_4 : 1 = s8_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 5 := lowSearch s8_B s8_l_4 (by decide +kernel)

def s9_T : Nat := 13744632839234567870
def s9_R : List Nat := [0,1,2]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (85,3,[1,2],false) := mkSlice (w := 0) s9_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_Z : List SliceD := [(85,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_Z_ok : ∀ p ∈ s9_Z, SliceProp true s9_R s9_T p := by
  intro p hp
  simp only [s9_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s9_s_0
set_option maxRecDepth 16384 in
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,16,32,128]
def s9_QM : List Nat := [1,64]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 3 6 2 4 1365 4095 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s9_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s9_d_3 : List (List Nat) := [[w0,w6,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [480]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 16384 in
theorem s9_n_3 : 1 = s9_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T : Nat := 17292397580289503226
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s10_B s9_B s9_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_Z : List SliceD := [(13107,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_Z_ok : ∀ p ∈ s10_Z, SliceProp true s10_R s10_T p := by
  intro p hp
  simp only [s10_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s10_s_0
set_option maxRecDepth 16384 in
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,13,14,15],[0,2,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,8192,16384,32768]
def s10_QM : List Nat := [1,4,4096]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 7 13 3 8 78536544841 549755813887 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s10_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s10_d_4 : List (List Nat) := [[w0,w6,w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [2016]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
def s10_x_4 := toC16 s10_d_4
set_option maxRecDepth 16384 in
theorem s10_n_4 : 1 = s10_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 13599952493558414524
def s11_R : List Nat := [0,1,2]
def s11_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (85,3,[1,2],false) := mkSlice (w := 0) s11_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_Z : List SliceD := [(85,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_Z_ok : ∀ p ∈ s11_Z, SliceProp true s11_R s11_T p := by
  intro p hp
  simp only [s11_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s11_s_0
set_option maxRecDepth 16384 in
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [4,8,16,32,128]
def s11_QM : List Nat := [1,2,64]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 7 5 3 8 4681 32767 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s11_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s11_d_3 : List (List Nat) := [[w0,w6,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [480]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
set_option maxRecDepth 16384 in
theorem s11_n_3 : 1 = s11_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 10083713430938749936
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,10,11),(1,8,10),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s12_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_1 : SliceProp true s12_R s12_T (4369,3,[2,3],false) := mkSlice (w := 0) s12_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_s_2 : SliceProp true s12_R s12_T (65280,3,[2,1,0],true) := mkSlice (w := 8) s12_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_Z : List SliceD := [(43690,4,[1,2,3],false),(4369,3,[2,3],false),(65280,3,[2,1,0],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_Z_ok : ∀ p ∈ s12_Z, SliceProp true s12_R s12_T p := by
  intro p hp
  simp only [s12_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact s12_s_0
  · exact s12_s_1
  · exact s12_s_2
set_option maxRecDepth 16384 in
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(3,0,2)]),(2,[])]
set_option maxRecDepth 16384 in
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[4,5,6,7,8,9,11,15],[0,1,2,3,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [16,32,64,128,256,512,2048,32768]
def s12_QM : List Nat := [1,2,4,8,1024,4096,8192,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 4 4 255 8 8 256 72340172838076673 18446744073709551615 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s12_P : List (List Nat) := [[1,2,3,0,5,6,4]]
set_option maxRecDepth 16384 in
def s12_d_4 : List (List Nat) := [[0xf000f000f000f00,w0,w6,w7,w2],[w130,w0,w7,w2],[w0,w6,0xf000f000f000f000,w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 4 [73217]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
def s12_x_4 := toC16 s12_d_4
set_option maxRecDepth 16384 in
theorem s12_n_4 : 3 = s12_d_4.length := rfl
set_option maxRecDepth 16384 in
def s12_d_5 : List (List Nat) := [[w0,w6,w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_5 : LevelN true s12_T 5 s12_d_5 := levelStep_fast (nl := 3) (nx := s12_x_4) (decHints s12_P 10 [0x622546e03ce0]) s12_cfg s12_l_4 s12_n_4 rfl (by decide +kernel)
def s12_x_5 := toC16 s12_d_5
set_option maxRecDepth 16384 in
theorem s12_n_5 : 1 = s12_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T : Nat := 12298392341016521388
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (255,3,[0,1,2],false) := mkSlice (w := 0) s13_B s6_B s6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_Z : List SliceD := [(255,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_Z_ok : ∀ p ∈ s13_Z, SliceProp true s13_R s13_T p := by
  intro p hp
  simp only [s13_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s13_s_0
set_option maxRecDepth 16384 in
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [4,8,32,128,512,2048,8192,32768]
def s13_QM : List Nat := [1,2,16,64,256,1024,4096,16384]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s13_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s13_d_3 : List (List Nat) := [[w0,w6,w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_3 : LevelN true s13_T 3 s13_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 1 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide +kernel)
def s13_x_3 := toC16 s13_d_3
set_option maxRecDepth 16384 in
theorem s13_n_3 : 1 = s13_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T : Nat := 12154001123948867488
def s14_R : List Nat := [0,1,2,3,4]
def s14_E : List (Nat × Nat × Nat) := [(0,4,5),(1,16,18),(2,1,5),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (858993459,6,[0,2,3,4],false) := mkSlice (w := 0) s14_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (1431655765,5,[3,1,4,2],false) := mkSlice (w := 0) s14_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_2 : SliceProp true s14_R s14_T (2863311530,5,[2,1,3,4],false) := mkSlice (w := 1) s14_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_3 : SliceProp true s14_R s14_T (252645135,6,[0,1,3,4],false) := mkSlice (w := 0) s14_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_4 : SliceProp true s14_R s14_T (3435973836,4,[0,3,2,4],false) := mkSlice (w := 2) s14_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_5 : SliceProp true s14_R s14_T (858980352,3,[3,2,0],true) := mkSlice (w := 16) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_6 : SliceProp true s14_R s14_T (252641280,3,[3,1,0],true) := mkSlice (w := 16) s14_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_7 : SliceProp true s14_R s14_T (13107,3,[0,3,2],false) := mkSlice (w := 0) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_8 : SliceProp true s14_R s14_T (52428,3,[0,3,2],false) := mkSlice (w := 2) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_9 : SliceProp true s14_R s14_T (3342387,3,[0,4,2],false) := mkSlice (w := 0) s14_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_10 : SliceProp true s14_R s14_T (855651072,3,[4,2,0],true) := mkSlice (w := 8) s14_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_Z : List SliceD := [(858993459,6,[0,2,3,4],false),(1431655765,5,[3,1,4,2],false),(2863311530,5,[2,1,3,4],false),(252645135,6,[0,1,3,4],false),(3435973836,4,[0,3,2,4],false),(858980352,3,[3,2,0],true),(252641280,3,[3,1,0],true),(13107,3,[0,3,2],false),(52428,3,[0,3,2],false),(3342387,3,[0,4,2],false),(855651072,3,[4,2,0],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_Z_ok : ∀ p ∈ s14_Z, SliceProp true s14_R s14_T p := by
  intro p hp
  simp only [s14_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s14_s_0
  · exact s14_s_1
  · exact s14_s_2
  · exact s14_s_3
  · exact s14_s_4
  · exact s14_s_5
  · exact s14_s_6
  · exact s14_s_7
  · exact s14_s_8
  · exact s14_s_9
  · exact s14_s_10
set_option maxRecDepth 16384 in
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(1,[(3,1,2)]),(2,[(3,1,3)]),(3,[(3,1,3)]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(3,[(0,2,3)]),(9,[]),(3,[(3,2,3)]),(10,[])]
set_option maxRecDepth 16384 in
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[5,7,8,9,10,11,13,15,16,17,19,21,23,27,29,31],[0,1,2,3,4,6,12,14,18,20,22,24,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [32,128,256,512,1024,2048,8192,32768,65536,131072,524288,2097152,8388608,134217728,536870912,2147483648]
def s14_QM : List Nat := [1,2,4,8,16,64,4096,16384,262144,1048576,4194304,16777216,33554432,67108864,268435456,1073741824]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 16 16 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s14_P : List (List Nat) := [[9,8,10,6,3,0,2,1,13,14,12,15,4,5,11,17],[7,16,18,19,20]]
set_option maxRecDepth 16384 in
def s14_d_5 : List (List Nat) := [[0x3333330033333300,w0,w7,w2,w5],[w0,0xccccffccccccffcc,w7,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [3552]) s14_cfg (LevelN_nil true s14_T 4) rfl rfl (by decide +kernel)
def s14_x_5 := toC16 s14_d_5
set_option maxRecDepth 16384 in
theorem s14_n_5 : 2 = s14_d_5.length := rfl
set_option maxRecDepth 16384 in
def s14_d_6 : List (List Nat) := [[0xff000000ff00,w0,w6,w7,w2,w5],[0xff000000ff0000,w0,w6,w7,w2,w5],[w120,w0,w7,w2,w5],[w0,w6,w7,0xff000000ff000000,w2,w5],[w0,w6,w7,w2,w5,0xffffff00ffffff00]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_6 : LevelN true s14_T 6 s14_d_6 := levelStep_fast (nl := 2) (nx := s14_x_5) (decHints s14_P 106 [0x2e050e14b0e17660,0x662083e01e10e088,0x23b3b0e0b0e92e27,0x2b2b1b00e0b1e90e,0xe355115b15b3e31b,0x32b111b2b1b2b1b1,0x5e23b3b76721129e,0x60070e2820e84ea,0xe085e06b1e153e10,544]) s14_cfg s14_l_5 s14_n_5 rfl (by decide +kernel)
def s14_x_6 := toC16 s14_d_6
set_option maxRecDepth 16384 in
theorem s14_n_6 : 5 = s14_d_6.length := rfl
set_option maxRecDepth 16384 in
def s14_d_7 : List (List Nat) := [[w0,w6,w7,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_7 : LevelN true s14_T 7 s14_d_7 := levelStep_fast (nl := 5) (nx := s14_x_6) (decHints s14_P 23 [0xe4676767671e41e5,0xb6b9b8b9e47b6e53,4]) s14_cfg s14_l_6 s14_n_6 rfl (by decide +kernel)
def s14_x_7 := toC16 s14_d_7
set_option maxRecDepth 16384 in
theorem s14_n_7 : 1 = s14_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 8 := lowSearch s14_B s14_l_7 (by decide +kernel)

def s15_T : Nat := 1853259525159131576
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (13107,3,[2,3,0],false) := mkSlice (w := 0) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_1 : SliceProp true s15_R s15_T (43690,3,[1,2,3],false) := mkSlice (w := 1) s15_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_2 : SliceProp true s15_R s15_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s15_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_3 : SliceProp true s15_R s15_T (65280,4,[2,0,1],true) := mkSlice (w := 8) s15_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_4 : SliceProp true s15_R s15_T (61680,3,[3,1,0],true) := mkSlice (w := 4) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_5 : SliceProp true s15_R s15_T (255,3,[0,2,1],false) := mkSlice (w := 0) s15_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_s_6 : SliceProp true s15_R s15_T (3840,3,[0,1],true) := mkSlice (w := 8) s15_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_Z : List SliceD := [(13107,3,[2,3,0],false),(43690,3,[1,2,3],false),(3855,4,[0,1,3],false),(65280,4,[2,0,1],true),(61680,3,[3,1,0],true),(255,3,[0,2,1],false),(3840,3,[0,1],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_Z_ok : ∀ p ∈ s15_Z, SliceProp true s15_R s15_T p := by
  intro p hp
  simp only [s15_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s15_s_0
  · exact s15_s_1
  · exact s15_s_2
  · exact s15_s_3
  · exact s15_s_4
  · exact s15_s_5
  · exact s15_s_6
set_option maxRecDepth 16384 in
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(2,[(3,0,2)]),(3,[(3,0,2)]),(6,[])]
set_option maxRecDepth 16384 in
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[3,4,5,7,8,11,12],[0,1,2,6,9,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [8,16,32,128,256,2048,4096]
def s15_QM : List Nat := [1,2,4,64,512,1024,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 9 9 511 7 9 512 18049651735527937 9223372036854775807 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s15_P : List (List Nat) := [[1,3,0,4,2,5,9,10,8,11,12,13,14,15,19,18],[16,17,20,6,7,22,26,25,27,28,21,23,29,24]]
set_option maxRecDepth 16384 in
def s15_d_3 : List (List Nat) := [[w84,w102,w7,w2],[w85,w103,w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
set_option maxRecDepth 16384 in
theorem s15_n_3 : 2 = s15_d_3.length := rfl
set_option maxRecDepth 16384 in
def s15_d_4 : List (List Nat) := [[w129,w0,w103,w7,w2],[w132,w0,w6,w7,w2],[w104,w13,w6,w7,w2],[w104,w0,w7,w35,w2],[w131,w84,w6,w7,w2],[w84,w13,w6,w7,w2],[w0,w103,w7,w35,w2],[0x22aa22aa22aa22aa,w0,w6,w7,w2],[w152,w0,w6,w7,w2],[0x88aa88aa88aa88aa,w0,w6,w7,w2],[0xa2a2a2a2a2a2a2a2,w0,w6,w7,w2],[w85,w0,w6,w7,w2],[w0,0xbb00bb00bb00bb00,w6,w7],[w0,w6,0xcececececececece,w7,w2],[w0,w6,0xddccddccddccddcc,w7,w2],[w0,w6,w102,w7,w2],[w0,w6,w7,0xf300f300f300f300],[w0,w6,w7,0xf500f500f500f500],[w0,w6,0xf3f0f3f0f3f0f3f0,w2],[w0,w6,w154,w2],[w0,w6,0xf5f0f5f0f5f0f5f0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 2) (nx := s15_x_3) (decHints s15_P 26 [0x552216070e476141,0x3300339b0e58b3]) s15_cfg s15_l_3 s15_n_3 rfl (by decide +kernel)
def s15_x_4 := toC16 s15_d_4
set_option maxRecDepth 16384 in
theorem s15_n_4 : 21 = s15_d_4.length := rfl
set_option maxRecDepth 16384 in
def s15_d_5 : List (List Nat) := [[w153,w0,w6,w7,w2],[w129,w0,w6,w7,w2],[w132,w0,w6,w7,w2],[w130,w0,w6,w7,w2],[w104,w0,w6,w7,w2],[w131,w0,w6,w7,w2],[w84,w0,w6,w7,w2],[w13,w0,w6,w7,w2],[w0,0xcc00cc00cc00cc00,w6,w7,w2],[w0,w6,w103,w7,w2],[w0,w6,w7,w119,w2],[w0,w6,w7,w35,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_5 : LevelN true s15_T 5 s15_d_5 := levelStep_fast (nl := 21) (nx := s15_x_4) (decHints s15_P 225 [0xb530e11e323ab244,0xe23b00243434433b,0x31e26cb520e10e30,0x251154334002243,0x55db355114b00520,0x20e015115510e544,0x500e1004400eb30e,0xc0e02a0920e0fb,0xe00b5544001c3002,0x51124330e2721551,0x4252c2110b1b0e20,0x515100e191b00433,0x20e1554331e25b02,0x15033462b071e020,0x15336b0021e04401,0x33440337b34a2b01,0x31153420e4]) s15_cfg s15_l_4 s15_n_4 rfl (by decide +kernel)
def s15_x_5 := toC16 s15_d_5
set_option maxRecDepth 16384 in
theorem s15_n_5 : 12 = s15_d_5.length := rfl
set_option maxRecDepth 16384 in
def s15_d_6 : List (List Nat) := [[w0,w6,w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_6 : LevelN true s15_T 6 s15_d_6 := levelStep_fast (nl := 12) (nx := s15_x_5) (decHints s15_P 22 [0x115b463b40b94b2b,0x1e8a116b477b41b]) s15_cfg s15_l_5 s15_n_5 rfl (by decide +kernel)
def s15_x_6 := toC16 s15_d_6
set_option maxRecDepth 16384 in
theorem s15_n_6 : 1 = s15_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 7 := lowSearch s15_B s15_l_6 (by decide +kernel)

def s16_T : Nat := 1853435447019616696
def s16_R : List Nat := [0,1,2,3,4]
def s16_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,13,29)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s16_s_0 : SliceProp true s16_R s16_T (4294901760,7,[0,1,2,3],false) := mkSlice (w := 16) s16_B s15_B s15_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_Z : List SliceD := [(4294901760,7,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_Z_ok : ∀ p ∈ s16_Z, SliceProp true s16_R s16_T p := by
  intro p hp
  simp only [s16_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s16_s_0
set_option maxRecDepth 16384 in
def s16_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[3,4,5,7,8,11,12,13,15,19,20,21,23,24,27,28],[0,1,2,6,9,10,14,16,17,18,22,25,26,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [8,16,32,128,256,2048,4096,8192,32768,524288,1048576,2097152,8388608,16777216,134217728,268435456]
def s16_QM : List Nat := [1,2,4,64,512,1024,16384,65536,131072,262144,4194304,33554432,67108864,536870912,1073741824,2147483648]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 1 1 65535 16 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,65535]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s16_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s16_d_7 : List (List Nat) := [[w0,w6,w7,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_7 : LevelN true s16_T 7 s16_d_7 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 2 [118752]) s16_cfg (LevelN_nil true s16_T 6) rfl rfl (by decide +kernel)
def s16_x_7 := toC16 s16_d_7
set_option maxRecDepth 16384 in
theorem s16_n_7 : 1 = s16_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 8 := lowSearch s16_B s16_l_7 (by decide +kernel)

def s17_T : Nat := 4485090715960753726
def s17_R : List Nat := [0,1,2]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (85,3,[1,2],false) := mkSlice (w := 0) s17_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_Z : List SliceD := [(85,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_Z_ok : ∀ p ∈ s17_Z, SliceProp true s17_R s17_T p := by
  intro p hp
  simp only [s17_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s17_s_0
set_option maxRecDepth 16384 in
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,16,32]
def s17_QM : List Nat := [1,64,128]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 7 5 3 8 4681 32767 s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s17_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s17_d_3 : List (List Nat) := [[w0,w6,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_3 : LevelN true s17_T 3 s17_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [480]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide +kernel)
def s17_x_3 := toC16 s17_d_3
set_option maxRecDepth 16384 in
theorem s17_n_3 : 1 = s17_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T : Nat := 283168147373949934
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s18_B s17_B s17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_Z : List SliceD := [(3855,4,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_Z_ok : ∀ p ∈ s18_Z, SliceProp true s18_R s18_T p := by
  intro p hp
  simp only [s18_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s18_s_0
set_option maxRecDepth 16384 in
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,32,64,128,256,512]
def s18_QM : List Nat := [1,16,1024,2048,4096,8192,16384,32768]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s18_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s18_d_4 : List (List Nat) := [[w0,w6,w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [1504]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide +kernel)
def s18_x_4 := toC16 s18_d_4
set_option maxRecDepth 16384 in
theorem s18_n_4 : 1 = s18_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T : Nat := 274160810678158286
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s19_B s17_B s17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_Z : List SliceD := [(3855,4,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_Z_ok : ∀ p ∈ s19_Z, SliceProp true s19_R s19_T p := by
  intro p hp
  simp only [s19_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s19_s_0
set_option maxRecDepth 16384 in
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,8,64,128,256,512]
def s19_QM : List Nat := [1,16,32,1024,2048,4096,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 1 1 511 7 9 512 18049651735527937 9223372036854775807 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s19_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s19_d_4 : List (List Nat) := [[w0,w6,w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 2 [1504]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
set_option maxRecDepth 16384 in
theorem s19_n_4 : 1 = s19_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 17220338886723170042
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_Z : List SliceD := []
theorem s20_Z_ok : ∀ p ∈ s20_Z, SliceProp true s20_R s20_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s20_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192,16384,32768]
def s20_QM : List Nat := [1,4,256,4096]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 0 0 15 12 4 16 18764998447377 281474976710655 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s20_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s20_d_3 : List (List Nat) := [[w0,w6,w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_3 : LevelN true s20_T 3 s20_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 0 []) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide +kernel)
def s20_x_3 := toC16 s20_d_3
set_option maxRecDepth 16384 in
theorem s20_n_3 : 1 = s20_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T : Nat := 215613122155512574
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s21_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_Z : List SliceD := [(3855,3,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_Z_ok : ∀ p ∈ s21_Z, SliceProp true s21_R s21_T p := by
  intro p hp
  simp only [s21_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s21_s_0
set_option maxRecDepth 16384 in
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,16,32,64,128,512]
def s21_QM : List Nat := [1,256,1024,2048,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s21_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s21_d_3 : List (List Nat) := [[w0,w6,w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
set_option maxRecDepth 16384 in
theorem s21_n_3 : 1 = s21_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 211109453807616750
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_Z : List SliceD := []
theorem s22_Z_ok : ∀ p ∈ s22_Z, SliceProp true s22_R s22_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s22_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,8,32,64,128,512]
def s22_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s22_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s22_d_3 : List (List Nat) := [[w0,w6,w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_3 : LevelN true s22_T 3 s22_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide +kernel)
def s22_x_3 := toC16 s22_d_3
set_option maxRecDepth 16384 in
theorem s22_n_3 : 1 = s22_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T : Nat := 7318040158535608
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (4294901760,5,[3,2,0,1],true) := mkSlice (w := 16) s23_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_1 : SliceProp true s23_R s23_T (858993459,5,[2,3,0,4],false) := mkSlice (w := 0) s23_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_2 : SliceProp true s23_R s23_T (1431655765,5,[2,3,1,4],false) := mkSlice (w := 0) s23_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_3 : SliceProp true s23_R s23_T (16711680,4,[2,0,1],true) := mkSlice (w := 16) s23_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_4 : SliceProp true s23_R s23_T (286331153,4,[2,3,4],false) := mkSlice (w := 0) s23_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_5 : SliceProp true s23_R s23_T (84215045,4,[3,1,4],false) := mkSlice (w := 0) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_6 : SliceProp true s23_R s23_T (50529027,4,[3,0,4],false) := mkSlice (w := 0) s23_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_7 : SliceProp true s23_R s23_T (252645135,7,[0,1,3,4],false) := mkSlice (w := 0) s23_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_8 : SliceProp true s23_R s23_T (16711935,7,[0,1,2,4],false) := mkSlice (w := 0) s23_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_9 : SliceProp true s23_R s23_T (65535,4,[3,0,2,1],false) := mkSlice (w := 0) s23_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_10 : SliceProp true s23_R s23_T (2863311530,4,[1,2,3,4],false) := mkSlice (w := 1) s23_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_11 : SliceProp true s23_R s23_T (3435973836,4,[0,3,2,4],false) := mkSlice (w := 2) s23_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_12 : SliceProp true s23_R s23_T (4042322160,4,[4,1,0,3],true) := mkSlice (w := 4) s23_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_13 : SliceProp true s23_R s23_T (168430090,3,[1,3,4],false) := mkSlice (w := 1) s23_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_14 : SliceProp true s23_R s23_T (11141290,3,[1,2,4],false) := mkSlice (w := 1) s23_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_s_15 : SliceProp true s23_R s23_T (202116108,3,[0,3,4],false) := mkSlice (w := 2) s23_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_Z : List SliceD := [(4294901760,5,[3,2,0,1],true),(858993459,5,[2,3,0,4],false),(1431655765,5,[2,3,1,4],false),(16711680,4,[2,0,1],true),(286331153,4,[2,3,4],false),(84215045,4,[3,1,4],false),(50529027,4,[3,0,4],false),(252645135,7,[0,1,3,4],false),(16711935,7,[0,1,2,4],false),(65535,4,[3,0,2,1],false),(2863311530,4,[1,2,3,4],false),(3435973836,4,[0,3,2,4],false),(4042322160,4,[4,1,0,3],true),(168430090,3,[1,3,4],false),(11141290,3,[1,2,4],false),(202116108,3,[0,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_Z_ok : ∀ p ∈ s23_Z, SliceProp true s23_R s23_T p := by
  intro p hp
  simp only [s23_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s23_s_0
  · exact s23_s_1
  · exact s23_s_2
  · exact s23_s_3
  · exact s23_s_4
  · exact s23_s_5
  · exact s23_s_6
  · exact s23_s_7
  · exact s23_s_8
  · exact s23_s_9
  · exact s23_s_10
  · exact s23_s_11
  · exact s23_s_12
  · exact s23_s_13
  · exact s23_s_14
  · exact s23_s_15
set_option maxRecDepth 16384 in
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[(3,0,3)]),(7,[(3,1,3)]),(7,[]),(8,[(0,0,1)]),(9,[]),(8,[(0,0,1),(2,3,4),(1,2,5)]),(8,[(0,0,1),(2,3,4)]),(8,[(0,0,1),(3,0,3)]),(8,[(1,0,1)]),(7,[(1,0,1)]),(7,[(1,0,1),(2,3,4)]),(8,[(1,0,1),(2,3,4),(1,2,5)]),(4,[(1,0,2)]),(8,[(1,0,1),(2,3,4)]),(8,[(2,0,1)]),(8,[(2,0,1),(2,3,4)]),(8,[(3,0,1),(1,2,4)]),(8,[(3,0,1)]),(8,[(3,0,1),(2,3,4)]),(8,[(3,0,3),(3,0,1)]),(10,[]),(6,[(3,1,2)]),(8,[]),(8,[(0,0,3)]),(7,[(1,0,3)]),(7,[(1,0,3),(3,1,4)]),(7,[(3,0,3),(1,1,4)]),(11,[]),(8,[(3,0,3),(1,1,4)]),(8,[(3,0,3),(1,2,4)]),(3,[(3,0,1)]),(12,[]),(13,[]),(14,[]),(8,[(3,0,3)]),(8,[(0,1,3)]),(7,[(1,1,3)]),(7,[(1,1,3),(3,0,4)]),(8,[(3,1,3),(1,2,4)]),(3,[(3,0,2)]),(15,[]),(8,[(3,1,3)])]
set_option maxRecDepth 16384 in
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[3,4,5,7,8,9,10,11,12,13,14,15,16,19,20],[0,1,2,6,17,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [8,16,32,128,256,512,1024,2048,4096,8192,16384,32768,65536,524288,1048576]
def s23_QM : List Nat := [1,2,4,64,131072,262144,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 49 49 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s23_P : List (List Nat) := [[4,3,6,5,1,45,11,36,15,2,39,41,7,48,24,21],[8,29,10,27,30,42,23,37,34,9,16,19,25,31,20,13],[40,22,43,28,47,49,26,14,35,18,12,0,32,17,50,51],[33,38,46,54,52,55,53,44,56,59,60,57,58,65,63,62],[66,67,61,64,68]]
set_option maxRecDepth 16384 in
def s23_d_4 : List (List Nat) := [[w6,w155,w105,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 0 []) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
def s23_x_4 := toC16 s23_d_4
set_option maxRecDepth 16384 in
theorem s23_n_4 : 1 = s23_d_4.length := rfl
set_option maxRecDepth 16384 in
def s23_d_5 : List (List Nat) := [[w86,w84,w6,w105,w2,w5],[w0,w133,w6,w134,w2,w5],[w0,w6,w135,w105,w2,w5],[w86,w6,w155,w7,w2,w5],[w136,w6,w156,w2,w5],[w0,w6,0xf1f1f0f0f1f1f0f0,w2,w5],[w0,w6,w156,w2,w5],[w0,w6,0xf7f7f0f0f7f7f0f0,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_5 : LevelN true s23_T 5 s23_d_5 := levelStep_fast (nl := 1) (nx := s23_x_4) (decHints s23_P 15 [0x3eec3ecbaaac8bac,0x3efc2ecb0ea]) s23_cfg s23_l_4 s23_n_4 rfl (by decide +kernel)
def s23_x_5 := toC16 s23_d_5
set_option maxRecDepth 16384 in
theorem s23_n_5 : 8 = s23_d_5.length := rfl
set_option maxRecDepth 16384 in
def s23_d_6 : List (List Nat) := [[0x1111000011110000,w0,w6,w7,w2,w5],[w104,w86,w6,w7,w2,w5],[w86,w84,w6,w7,w2,w5],[w120,w0,w133,w6,w7,w2,w5],[w120,w0,w6,w134,w2,w5],[0x3333222233332222,w0,w6,w7,w2,w5],[w86,w0,w6,w135,w7,w2,w5],[w86,w0,w6,w105,w2,w5],[w136,w0,w6,w7,w2,w5],[w136,w6,w7,w2,w5],[0x7777000077770000,w0,w6,w7,w2,w5],[w37,w6,w7,w2,w5],[w0,0xbbbb0000bbbb0000,w6,w7,w2,w5],[w0,w133,w6,w7,w2,w5],[w0,w6,0xdddd0000dddd0000,w7,w2,w5],[w0,w6,w135,w7,w2,w5],[w0,w6,0xf0f0fcfcf0f0fcfc,w2,w5],[w0,w6,w134,w2,w5],[w0,w6,w154,w2,w5],[w0,w6,w105,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_6 : LevelN true s23_T 6 s23_d_6 := levelStep_fast (nl := 8) (nx := s23_x_5) (decHints s23_P 335 [0x3c1e2d8d2d660606,0x118b8b3e3c1e01e,0x8b8b0d0d0bcbc2e,0x8c8c99bcbc8b8b0e,0xcccc3ac0e09d1ebc,0x61ecc0d0dcccc1e0,0x21e9c0c63d6a3d06,0x5560edb1e5221e5,0x1005e11e1d0d0d1e,0xb5d4d0663e11d1d1,0x70e30c64d0e8b108,0x60e8b78b8bac331e,0xaad0ea0e00e8b1e7,0x9e10ea2e05e130e,0x10ecdbda8c8cdbdb,0x665e005fe12e8c7e,0x4c4c441e4c1e3dd3,0x17e04c4c444c4c99,0xc1c1e004fe13e05e,0xc1c441e1c1e23e01,0x65c5c1edb1e1c441,0x5c1e01e5c1ea1e06,0x6c6c3e06c6c3e01e,0x6c6c991e6c1e300,0x6000edbdcdc1db6e,0xdcdc1e01edc1e5d,0xe0c04fe13e05e17e,0x67d7d63e59c6d6d2,0xb4e57d7d23e51e9c,0x1ebb7e00e5660e5,0x1e21ebb3e21ebb7e,0xb33e70ea2e0c1ebb,0xcb63e7a6d6daacbc,0xe7660e1b3e76cb]) s23_cfg s23_l_5 s23_n_5 rfl (by decide +kernel)
def s23_x_6 := toC16 s23_d_6
set_option maxRecDepth 16384 in
theorem s23_n_6 : 20 = s23_d_6.length := rfl
set_option maxRecDepth 16384 in
def s23_d_7 : List (List Nat) := [[0xaaaa0000aaaa,w0,w6,w7,w2,w5],[0xcccc0000cccc,w0,w6,w7,w2,w5],[w132,w0,w6,w7,w2,w5],[w120,w0,w6,w7,w2,w5],[w104,w0,w6,w7,w2,w5],[w86,w0,w6,w7,w2,w5],[w84,w0,w6,w7,w2,w5],[0xaaaa0000aaaa0000,w0,w6,w7,w2,w5],[w0,0xcccc0000cccc0000,w6,w7,w2,w5],[w0,w6,w103,w7,w2,w5],[w0,w6,w7,w2,w5,0xffffaaaaffffaaaa],[w0,w6,w7,w2,w5,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_7 : LevelN true s23_T 7 s23_d_7 := levelStep_fast (nl := 20) (nx := s23_x_6) (decHints s23_P 363 [0x6e17e05e15e3be0,0x20f2ce004fe13e01,0xe05e17e08e11b2e2,0x4b5e36e0ce106e13,0xbae030f0e910e92e,0xe4b1e01e4b7e01e4,0x640f9d001e4b1e33,0xf5bbd0e5b0e100ac,0xe5b5e05e2b3e5b50,0x2e2b2e261103e2b0,0x1e5b2e2b1100e144,0xbeb2e260f27e01e1,0xae070f0e410e45e3,0x1e3b5e23d2e01e3b,0xe11e3b1e21e3b3e2,0xe1b00ac680fad000,0x5e0b3e1b90f1bdd0,0xe0b2e33d0e04d1e9,0x3e0b1e1b100e1992,0x1e11e1b3e0b6110,0xe410e42e7b5e36e,0xe44d2e91e7bae0ed,0xb1e31e7b3e21e7b3,0xb992e9b5e3be01e7,0x5e00e1991e9b9e01,0xe11e33e9b1e01e9b,0x5e27e01eab00fe01,0x41eab3e45b442eab,0xe11e21eab1e20e14,0xe81efb6e01e8de01,0x10e05e82efb4e03,0xe01e81efb3e8ac0e,0x2c11b3e103e11e32,0x2c8e18d2e108e11e,0x8e10e7c2e0ce14e,0x2e210f100f2e1fd1,0x4e7c9e15b3e103e1,3297]) s23_cfg s23_l_6 s23_n_6 rfl (by decide +kernel)
def s23_x_7 := toC16 s23_d_7
set_option maxRecDepth 16384 in
theorem s23_n_7 : 12 = s23_d_7.length := rfl
set_option maxRecDepth 16384 in
def s23_d_8 : List (List Nat) := [[w0,w6,w7,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_8 : LevelN true s23_T 8 s23_d_8 := levelStep_fast (nl := 12) (nx := s23_x_7) (decHints s23_P 26 [0xe6b1eebbd4d10fad,0xe6b1eeb8daceddd3,0xeb3e6b9d3dfd00f3,0x1e6b1e]) s23_cfg s23_l_7 s23_n_7 rfl (by decide +kernel)
def s23_x_8 := toC16 s23_d_8
set_option maxRecDepth 16384 in
theorem s23_n_8 : 1 = s23_d_8.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 9 := lowSearch s23_B s23_l_8 (by decide +kernel)

def stop_T : Nat := 6196795789822349006
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,7,15),(4,0,16),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (3689348814741910323,8,[2,5,4,0,3],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (12297829382473034410,8,[3,1,4,5,2],true) := mkSlice (w := 1) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (281470681808895,8,[2,5,1,0,3],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (3674993371882992384,7,[2,5,4,0],false) := mkSlice (w := 8) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (18374966859414961920,9,[2,5,1,4,0],false) := mkSlice (w := 8) stop_B s23_B s23_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_Z : List SliceD := [(3689348814741910323,8,[2,5,4,0,3],false),(12297829382473034410,8,[3,1,4,5,2],true),(281470681808895,8,[2,5,1,0,3],false),(3674993371882992384,7,[2,5,4,0],false),(18374966859414961920,9,[2,5,1,4,0],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_Z_ok : ∀ p ∈ stop_Z, SliceProp true stop_R stop_T p := by
  intro p hp
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact stop_s_0
  · exact stop_s_1
  · exact stop_s_2
  · exact stop_s_3
  · exact stop_s_4
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[(0,0,1)]),(4,[(1,0,1)]),(4,[(2,0,1)]),(4,[(3,0,1)])]
set_option maxRecDepth 16384 in
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[1,2,3,6,7,9,10,11,14,16,17,18,19,20,21,22,23,24,26,28,30,36,37,38,39,44,45,46,48,49,50,51,52,53,54,55,56,58,60,62],[0,4,5,8,12,13,15,25,27,29,31,32,33,34,35,40,41,42,43,47,57,59,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [2,4,8,64,128,512,1024,2048,16384,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,67108864,268435456,1073741824,68719476736,137438953472,274877906944,549755813888,17592186044416,35184372088832,70368744177664,281474976710656,562949953421312,1125899906842624,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,72057594037927936,288230376151711744,1152921504606846976,4611686018427387904]
def stop_QM : List Nat := [1,16,32,256,4096,8192,32768,33554432,134217728,536870912,2147483648,4294967296,8589934592,17179869184,34359738368,1099511627776,2199023255552,4398046511104,8796093022208,140737488355328,144115188075855872,576460752303423488,2305843009213693952,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 8 8 16777215 40 24 16777216 (ofL [281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832,281474993487873,68719480832]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_P : List (List Nat) := [[1,2,0,7,3,4,5,6]]
set_option maxRecDepth 16384 in
def stop_d_9 : List (List Nat) := [[w0,w6,w7,w2,w5,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 17 [0xe15e41e17e204fe0,0x3e16e37653]) stop_cfg (LevelN_nil true stop_T 8) rfl rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
theorem stop_n_9 : 1 = stop_d_9.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 10 := lowSearch stop_B stop_l_9 (by decide +kernel)

def s24_T : Nat := 1925881177268951738
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s24_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_Z : List SliceD := [(65280,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_Z_ok : ∀ p ∈ s24_Z, SliceProp true s24_R s24_T p := by
  intro p hp
  simp only [s24_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s24_s_0
set_option maxRecDepth 16384 in
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,3,4,5,7,9,11,12],[0,2,6,8,10,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,8,16,32,128,512,2048,4096]
def s24_QM : List Nat := [1,4,64,256,1024,8192,16384,32768]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s24_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s24_d_4 : List (List Nat) := [[w0,w6,w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_4 : LevelN true s24_T 4 s24_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [1504]) s24_cfg (LevelN_nil true s24_T 3) rfl rfl (by decide +kernel)
def s24_x_4 := toC16 s24_d_4
set_option maxRecDepth 16384 in
theorem s24_n_4 : 1 = s24_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 5 := lowSearch s24_B s24_l_4 (by decide +kernel)

def s25_T : Nat := 9867537350239750384
def s25_R : List Nat := [0,1,2,3]
def s25_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s25_B s6_B s6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_Z : List SliceD := [(52428,3,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_Z_ok : ∀ p ∈ s25_Z, SliceProp true s25_R s25_T p := by
  intro p hp
  simp only [s25_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s25_s_0
set_option maxRecDepth 16384 in
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [16,32,64,128,2048,32768]
def s25_QM : List Nat := [1,2,4,8,256,512,1024,4096,8192,16384]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s25_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s25_d_3 : List (List Nat) := [[w0,w6,w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_3 : LevelN true s25_T 3 s25_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 1 [0]) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide +kernel)
def s25_x_3 := toC16 s25_d_3
set_option maxRecDepth 16384 in
theorem s25_n_3 : 1 = s25_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 4 := lowSearch s25_B s25_l_3 (by decide +kernel)

def s26_T : Nat := 9838263952655026416
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (65535,4,[0,1,2,3],false) := mkSlice (w := 0) s26_B s25_B s25_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_Z : List SliceD := [(65535,4,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_Z_ok : ∀ p ∈ s26_Z, SliceProp true s26_R s26_T p := by
  intro p hp
  simp only [s26_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s26_s_0
set_option maxRecDepth 16384 in
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[4,5,6,7,11,15,19,23,27,31],[0,1,2,3,8,9,10,12,13,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [16,32,64,128,2048,32768,524288,8388608,134217728,2147483648]
def s26_QM : List Nat := [1,2,4,8,256,512,1024,4096,8192,16384,65536,131072,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s26_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s26_d_4 : List (List Nat) := [[w0,w6,w7,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_4 : LevelN true s26_T 4 s26_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [0]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide +kernel)
def s26_x_4 := toC16 s26_d_4
set_option maxRecDepth 16384 in
theorem s26_n_4 : 1 = s26_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T : Nat := 17216975480653020154
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (4278255360,5,[4,2,1,0],true) := mkSlice (w := 8) s27_B s8_B s8_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_Z : List SliceD := [(4278255360,5,[4,2,1,0],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_Z_ok : ∀ p ∈ s27_Z, SliceProp true s27_R s27_T p := by
  intro p hp
  simp only [s27_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s27_s_0
set_option maxRecDepth 16384 in
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[1,3,4,5,6,7,8,9,11,12,13,14,15,17,18,19,21,22,23,25,26,27,29,30,31],[0,2,10,16,20,24,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [2,8,16,32,64,128,256,512,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s27_QM : List Nat := [1,4,1024,65536,1048576,16777216,268435456]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 127 25 7 128 (ofL [72624976668147841,580999813345182728,283691315109952]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s27_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s27_d_5 : List (List Nat) := [[w0,w6,w7,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_5 : LevelN true s27_T 5 s27_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [3552]) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide +kernel)
def s27_x_5 := toC16 s27_d_5
set_option maxRecDepth 16384 in
theorem s27_n_5 : 1 = s27_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 6 := lowSearch s27_B s27_l_5 (by decide +kernel)

def s28_T : Nat := 283427632118165486
def s28_R : List Nat := [0,1,2,3,4]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (4294901760,5,[0,1,2,3],false) := mkSlice (w := 16) s28_B s18_B s18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_Z : List SliceD := [(4294901760,5,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_Z_ok : ∀ p ∈ s28_Z, SliceProp true s28_R s28_T p := by
  intro p hp
  simp only [s28_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s28_s_0
set_option maxRecDepth 16384 in
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,2,3,5,6,7,8,9,10,11,13,14,15,17,18,19,21,22,23,24,25],[0,4,12,16,20,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,4,8,32,64,128,256,512,1024,2048,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,16777216,33554432]
def s28_QM : List Nat := [1,16,4096,65536,1048576,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s28_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s28_d_5 : List (List Nat) := [[w0,w6,w7,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_5 : LevelN true s28_T 5 s28_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 2 [1504]) s28_cfg (LevelN_nil true s28_T 4) rfl rfl (by decide +kernel)
def s28_x_5 := toC16 s28_d_5
set_option maxRecDepth 16384 in
theorem s28_n_5 : 1 = s28_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 6 := lowSearch s28_B s28_l_5 (by decide +kernel)

def s29_T : Nat := 7957419012188434030
def s29_R : List Nat := [0,1,2]
def s29_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (240,3,[0,1],false) := mkSlice (w := 4) s29_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_Z : List SliceD := [(240,3,[0,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_Z_ok : ∀ p ∈ s29_Z, SliceProp true s29_R s29_T p := by
  intro p hp
  simp only [s29_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s29_s_0
set_option maxRecDepth 16384 in
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [2,4,8,32,64]
def s29_QM : List Nat := [1,16,128]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 1 1 7 5 3 8 4681 32767 s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s29_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s29_d_3 : List (List Nat) := [[w0,w6,w7]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_3 : LevelN true s29_T 3 s29_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 2 [480]) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide +kernel)
def s29_x_3 := toC16 s29_d_3
set_option maxRecDepth 16384 in
theorem s29_n_3 : 1 = s29_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)

def s30_T : Nat := 211368938551832302
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,25,29),(3,18,26),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (4294901760,4,[0,1,2,3],false) := mkSlice (w := 16) s30_B s22_B s22_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s30_Z : List SliceD := [(4294901760,4,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_Z_ok : ∀ p ∈ s30_Z, SliceProp true s30_R s30_T p := by
  intro p hp
  simp only [s30_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s30_s_0
set_option maxRecDepth 16384 in
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13,14,15,17,18,19,21,22,23,25],[0,4,8,12,16,20,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432]
def s30_QM : List Nat := [1,16,256,4096,65536,1048576,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s30_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s30_d_4 : List (List Nat) := [[w0,w6,w7,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 1 [0]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
set_option maxRecDepth 16384 in
theorem s30_n_4 : 1 = s30_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T : Nat := 274385111050276814
def s31_R : List Nat := [0,1,2,3,4]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,0,8),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (4294901760,5,[0,1,2,3],false) := mkSlice (w := 16) s31_B s19_B s19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s31_Z : List SliceD := [(4294901760,5,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_Z_ok : ∀ p ∈ s31_Z, SliceProp true s31_R s31_T p := by
  intro p hp
  simp only [s31_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s31_s_0
set_option maxRecDepth 16384 in
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,2,3,6,7,8,9,10,11,14,15,17,18,19,22,23,24,25],[0,4,5,12,13,16,20,21,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,4,8,64,128,256,512,1024,2048,16384,32768,131072,262144,524288,4194304,8388608,16777216,33554432]
def s31_QM : List Nat := [1,16,32,4096,8192,65536,1048576,2097152,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 16383 18 14 16384 (ofL [72061992352890881,4503874522055680,281492157628480,288247969411563524]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,4095]) s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s31_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s31_d_5 : List (List Nat) := [[w0,w6,w7,w2,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_5 : LevelN true s31_T 5 s31_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 2 [2528]) s31_cfg (LevelN_nil true s31_T 4) rfl rfl (by decide +kernel)
def s31_x_5 := toC16 s31_d_5
set_option maxRecDepth 16384 in
theorem s31_n_5 : 1 = s31_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 6 := lowSearch s31_B s31_l_5 (by decide +kernel)

def s32_T : Nat := 4539134736135503614
def s32_R : List Nat := [0,1,2,3]
def s32_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (65280,4,[0,1,2],false) := mkSlice (w := 8) s32_B s17_B s17_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_Z : List SliceD := [(65280,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_Z_ok : ∀ p ∈ s32_Z, SliceProp true s32_R s32_T p := by
  intro p hp
  simp only [s32_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s32_s_0
set_option maxRecDepth 16384 in
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192]
def s32_QM : List Nat := [1,256,16384,32768]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 15 12 4 16 18764998447377 281474976710655 s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s32_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s32_d_4 : List (List Nat) := [[w0,w6,w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 2 [1504]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
def s32_x_4 := toC16 s32_d_4
set_option maxRecDepth 16384 in
theorem s32_n_4 : 1 = s32_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T : Nat := 3093457196460944110
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s33_Z : List SliceD := []
theorem s33_Z_ok : ∀ p ∈ s33_Z, SliceProp true s33_R s33_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s33_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[1,2,3,5,6,7,9,11,13],[0,4,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [2,4,8,32,64,128,512,2048,8192]
def s33_QM : List Nat := [1,16,256,1024,4096,16384,32768]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s33_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s33_d_3 : List (List Nat) := [[w0,w6,w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 0 []) s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide +kernel)
def s33_x_3 := toC16 s33_d_3
set_option maxRecDepth 16384 in
theorem s33_n_3 : 1 = s33_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 4 := lowSearch s33_B s33_l_3 (by decide +kernel)

def s34_T : Nat := 3381691970726276846
def s34_R : List Nat := [0,1,2,3]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s34_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_Z : List SliceD := [(65280,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_Z_ok : ∀ p ∈ s34_Z, SliceProp true s34_R s34_T p := by
  intro p hp
  simp only [s34_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s34_s_0
set_option maxRecDepth 16384 in
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s34_QM : List Nat := [1,16,256,4096,16384,32768]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s34_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s34_d_3 : List (List Nat) := [[w0,w6,w7,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_3 : LevelN true s34_T 3 s34_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 1 [0]) s34_cfg (LevelN_nil true s34_T 2) rfl rfl (by decide +kernel)
def s34_x_3 := toC16 s34_d_3
set_option maxRecDepth 16384 in
theorem s34_n_3 : 1 = s34_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 4 := lowSearch s34_B s34_l_3 (by decide +kernel)

def cap_T : Nat := 12249948283887202609
set_option maxHeartbeats 0 in
theorem cap_T64 : cap_T < 2 ^ 64 := by decide +kernel
set_option maxHeartbeats 0 in
theorem cap_raw : rawOK cap_T stop_T = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cap_s_0 : SliceProp true stop_R stop_T (3689348814741910323,8,[2,5,4,0,3],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_1 : SliceProp true stop_R stop_T (12297829382473034410,8,[3,1,4,5,2],true) := mkSlice (w := 1) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_2 : SliceProp true stop_R stop_T (217020518514230019,5,[4,5,0,3],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_3 : SliceProp true stop_R stop_T (18374966859414961920,9,[2,5,1,4,0],false) := mkSlice (w := 8) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_4 : SliceProp true stop_R stop_T (14757395258967641292,5,[0,3,5,2,4],true) := mkSlice (w := 2) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_5 : SliceProp true stop_R stop_T (281470681808895,8,[2,5,1,0,3],false) := mkSlice (w := 0) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_6 : SliceProp true stop_R stop_T (11574427654092267680,4,[5,1,4,3],false) := mkSlice (w := 5) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_7 : SliceProp true stop_R stop_T (71777214294589695,6,[4,2,1,0,5],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_8 : SliceProp true stop_R stop_T (4294967295,6,[1,4,2,0,3],false) := mkSlice (w := 0) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_9 : SliceProp true stop_R stop_T (50529027,4,[0,4,3],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_10 : SliceProp true stop_R stop_T (18446744069414584320,5,[2,4,1,0,3],false) := mkSlice (w := 32) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_11 : SliceProp true stop_R stop_T (868082074056920076,4,[0,3,5,4],true) := mkSlice (w := 2) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_12 : SliceProp true stop_R stop_T (1085102592571150095,6,[1,4,5,0,3],false) := mkSlice (w := 0) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_13 : SliceProp true stop_R stop_T (146028888098,3,[2,5],true) := mkSlice (w := 1) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_14 : SliceProp true stop_R stop_T (252645135,5,[1,0,4,3],false) := mkSlice (w := 0) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_15 : SliceProp true stop_R stop_T (365072220245,3,[2,1,5],false) := mkSlice (w := 0) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_16 : SliceProp true stop_R stop_T (2314885530818453536,3,[5,4,3],false) := mkSlice (w := 5) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_17 : SliceProp true stop_R stop_T (187647121205930,6,[3,1,5,2],true) := mkSlice (w := 1) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_18 : SliceProp true stop_R stop_T (176609055252640,3,[5,1,3],false) := mkSlice (w := 5) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_19 : SliceProp true stop_R stop_T (12249977906276641280,5,[4,1,2,5],true) := mkSlice (w := 9) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_20 : SliceProp true stop_R stop_T (578721382704613384,3,[3,5,4],true) := mkSlice (w := 3) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_21 : SliceProp true stop_R stop_T (186916976765440,4,[1,2,5],true) := mkSlice (w := 9) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_22 : SliceProp true stop_R stop_T (2449995581255328256,4,[4,2,5],true) := mkSlice (w := 9) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_23 : SliceProp true stop_R stop_T (12297829379609722880,4,[2,4,1,3],false) := mkSlice (w := 33) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_24 : SliceProp true stop_R stop_T (37383395353088,3,[2,5],true) := mkSlice (w := 9) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_25 : SliceProp true stop_R stop_T (858993459,5,[4,2,0,3],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_26 : SliceProp true stop_R stop_T (150117696964744,3,[3,5,2],true) := mkSlice (w := 3) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_27 : SliceProp true stop_R stop_T (65535,4,[1,0,3,2],false) := mkSlice (w := 0) stop_B s33_B s33_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_28 : SliceProp true stop_R stop_T (14699973487531969536,4,[0,5,2,4],true) := mkSlice (w := 10) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_29 : SliceProp true stop_R stop_T (216176080698999552,4,[4,5,0],false) := mkSlice (w := 8) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_30 : SliceProp true stop_R stop_T (864704322795998208,3,[0,5,4],true) := mkSlice (w := 10) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_31 : SliceProp true stop_R stop_T (17294086455919964160,4,[5,1,4,0],false) := mkSlice (w := 12) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_32 : SliceProp true stop_R stop_T (251662080,4,[1,0,4],false) := mkSlice (w := 8) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_33 : SliceProp true stop_R stop_T (855651072,4,[4,2,0],false) := mkSlice (w := 8) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_34 : SliceProp true stop_R stop_T (3689348813882916864,4,[2,4,0,3],false) := mkSlice (w := 32) stop_B s34_B s34_L (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_Z : List SliceD := [(3689348814741910323,8,[2,5,4,0,3],false),(12297829382473034410,8,[3,1,4,5,2],true),(217020518514230019,5,[4,5,0,3],false),(18374966859414961920,9,[2,5,1,4,0],false),(14757395258967641292,5,[0,3,5,2,4],true),(281470681808895,8,[2,5,1,0,3],false),(11574427654092267680,4,[5,1,4,3],false),(71777214294589695,6,[4,2,1,0,5],false),(4294967295,6,[1,4,2,0,3],false),(50529027,4,[0,4,3],false),(18446744069414584320,5,[2,4,1,0,3],false),(868082074056920076,4,[0,3,5,4],true),(1085102592571150095,6,[1,4,5,0,3],false),(146028888098,3,[2,5],true),(252645135,5,[1,0,4,3],false),(365072220245,3,[2,1,5],false),(2314885530818453536,3,[5,4,3],false),(187647121205930,6,[3,1,5,2],true),(176609055252640,3,[5,1,3],false),(12249977906276641280,5,[4,1,2,5],true),(578721382704613384,3,[3,5,4],true),(186916976765440,4,[1,2,5],true),(2449995581255328256,4,[4,2,5],true),(12297829379609722880,4,[2,4,1,3],false),(37383395353088,3,[2,5],true),(858993459,5,[4,2,0,3],false),(150117696964744,3,[3,5,2],true),(65535,4,[1,0,3,2],false),(14699973487531969536,4,[0,5,2,4],true),(216176080698999552,4,[4,5,0],false),(864704322795998208,3,[0,5,4],true),(17294086455919964160,4,[5,1,4,0],false),(251662080,4,[1,0,4],false),(855651072,4,[4,2,0],false),(3689348813882916864,4,[2,4,0,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_Z_ok : ∀ p ∈ cap_Z, SliceProp true stop_R stop_T p := by
  intro p hp
  simp only [cap_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cap_s_0
  · exact cap_s_1
  · exact cap_s_2
  · exact cap_s_3
  · exact cap_s_4
  · exact cap_s_5
  · exact cap_s_6
  · exact cap_s_7
  · exact cap_s_8
  · exact cap_s_9
  · exact cap_s_10
  · exact cap_s_11
  · exact cap_s_12
  · exact cap_s_13
  · exact cap_s_14
  · exact cap_s_15
  · exact cap_s_16
  · exact cap_s_17
  · exact cap_s_18
  · exact cap_s_19
  · exact cap_s_20
  · exact cap_s_21
  · exact cap_s_22
  · exact cap_s_23
  · exact cap_s_24
  · exact cap_s_25
  · exact cap_s_26
  · exact cap_s_27
  · exact cap_s_28
  · exact cap_s_29
  · exact cap_s_30
  · exact cap_s_31
  · exact cap_s_32
  · exact cap_s_33
  · exact cap_s_34
set_option maxRecDepth 16384 in
def cap_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,3)]),(2,[]),(3,[(0,0,4),(1,2,5)]),(1,[(1,1,4)]),(1,[(1,1,4),(1,1,2)]),(3,[(1,2,3)]),(3,[(1,2,3),(0,0,4),(1,5,6)]),(4,[]),(5,[(0,0,3),(1,2,5)]),(3,[(1,2,4),(1,2,3),(1,0,3)]),(1,[(1,1,4),(1,1,2),(1,2,4)]),(3,[(1,0,3),(1,2,5),(1,2,3)]),(4,[(1,3,4)]),(6,[(1,1,2)]),(1,[(1,1,2),(1,4,5)]),(7,[]),(8,[]),(9,[]),(1,[(1,1,4),(1,2,4)]),(6,[]),(3,[(1,2,4),(1,1,3)]),(1,[(1,1,4),(1,2,3)]),(10,[]),(3,[(0,0,4)]),(5,[]),(5,[(0,0,3)]),(11,[]),(3,[(0,0,4),(1,3,5)]),(0,[(0,0,3),(1,2,5),(0,4,6)]),(5,[(0,0,1),(0,0,3),(0,4,6)]),(12,[(0,1,4)]),(5,[(0,0,3),(0,4,5)]),(1,[(1,2,4)]),(1,[(1,2,4),(1,1,2)]),(13,[]),(1,[(0,3,4),(1,2,4),(1,1,2)]),(14,[(0,2,3),(1,0,2)]),(3,[(1,2,3),(0,0,1),(0,0,4),(1,3,7)]),(1,[(0,3,4),(1,2,4)]),(5,[(0,0,1),(0,0,3)]),(14,[(0,2,3)]),(5,[(0,0,3),(1,1,5)]),(1,[(0,3,4),(1,2,5)]),(5,[(0,0,1),(0,3,5)]),(1,[(1,1,2),(0,3,4),(1,2,6)]),(3,[(0,0,1),(0,4,5)]),(1,[(0,3,4)]),(1,[(0,3,4),(1,1,2)]),(15,[]),(3,[(0,0,4),(1,1,5)]),(1,[(1,3,4)]),(1,[(1,1,2),(1,3,4)]),(1,[(1,3,4),(1,2,3)]),(16,[]),(9,[(0,1,2)]),(1,[(1,1,2)]),(3,[(0,0,4),(1,2,3),(1,0,3)]),(17,[(0,2,3)]),(3,[(1,0,3),(0,0,4)]),(3,[(0,0,4),(0,0,1)]),(1,[(1,2,3)]),(3,[(0,0,4),(1,1,3)]),(18,[]),(3,[]),(0,[(0,3,4)]),(19,[]),(20,[]),(14,[(0,1,3)]),(21,[]),(22,[]),(5,[(0,3,4)]),(23,[]),(2,[(0,2,3)]),(1,[(1,1,4),(0,3,5)]),(3,[(1,0,3),(1,2,3),(2,0,6),(2,4,7)]),(24,[]),(1,[(1,1,3)]),(25,[(0,2,3)]),(9,[(0,0,2)]),(26,[]),(3,[(0,0,1),(0,1,4),(1,0,6)]),(3,[(0,1,4)]),(5,[(0,1,3)]),(3,[(1,0,3),(0,1,4),(1,2,3)]),(3,[(1,0,3),(0,1,4)]),(3,[(1,0,2)]),(5,[(1,0,2)]),(0,[(1,0,2)]),(5,[(1,0,2),(0,1,5)]),(3,[(1,0,2),(1,3,5)]),(3,[(1,0,2),(0,1,5)]),(27,[]),(3,[(1,0,1),(1,2,5)]),(0,[(1,1,2)]),(5,[(1,1,2)]),(3,[(1,0,3),(1,2,3),(1,1,2)]),(3,[(1,2,3),(1,1,5),(1,0,3)]),(3,[(1,2,3),(1,1,5),(1,0,3),(1,1,7)]),(5,[(1,1,2),(1,0,1)]),(5,[(1,0,1),(1,1,2),(0,0,6)]),(3,[(1,2,3),(1,0,1),(1,0,3),(1,1,5),(0,7,8)]),(3,[(1,2,3),(1,1,2),(1,0,1)]),(5,[(0,2,4),(1,1,2),(1,0,1)]),(5,[(1,1,2),(0,0,5)]),(3,[(1,2,3),(1,0,3),(1,1,5),(0,6,7)]),(3,[(1,2,3),(1,1,2)]),(3,[(1,2,3),(1,1,5)]),(28,[]),(5,[(0,2,4),(1,1,2)]),(3,[(1,2,3),(1,0,3),(1,0,1)]),(29,[]),(3,[(1,0,3),(1,2,3)]),(3,[(1,2,3),(1,0,3),(0,1,6)]),(3,[(1,2,3),(2,0,5),(1,0,3)]),(0,[(1,0,2),(3,1,5)]),(5,[(0,0,1)]),(5,[(0,0,1),(0,2,4)]),(5,[(1,0,1)]),(3,[(1,2,3),(1,0,1)]),(5,[(0,2,4),(1,0,1)]),(30,[]),(0,[(0,2,4)]),(5,[(0,2,4)]),(5,[(2,0,2)]),(5,[(2,0,1)]),(3,[(0,0,1),(1,2,3),(1,0,3)]),(31,[(1,1,2)]),(5,[(2,0,1),(0,0,4)]),(32,[(1,0,2)]),(0,[(1,1,2),(1,0,5)]),(3,[(1,0,3),(1,2,3),(3,1,5)]),(3,[(1,0,3),(0,4,5),(1,2,3)]),(33,[(1,0,1)]),(3,[(1,0,3),(1,1,5),(1,2,3)]),(3,[(1,2,3),(1,0,3),(1,1,6),(1,1,5),(0,6,8)]),(3,[(1,2,3),(1,0,5)]),(3,[(0,0,1),(1,2,3)]),(3,[(1,2,3),(0,0,1),(1,3,6)]),(3,[(1,2,3),(1,1,2),(3,3,6)]),(3,[(1,1,2)]),(3,[(1,0,3),(1,1,2)]),(3,[(1,1,2),(1,0,1)]),(3,[(1,0,3)]),(5,[(0,0,1),(0,0,4)]),(31,[]),(3,[(0,0,1),(1,0,3)]),(3,[(1,0,3),(1,0,1)]),(3,[(1,0,3),(1,0,1),(3,3,6)]),(5,[(0,0,4)]),(3,[(1,0,3),(0,1,5)]),(3,[(1,0,1),(1,3,5)]),(3,[(1,0,3),(3,1,5)]),(3,[(1,0,3),(0,4,5)]),(3,[(1,0,3),(1,2,5)]),(3,[(1,0,3),(1,1,5)]),(3,[(1,0,3),(2,0,3)]),(3,[(0,0,1)]),(3,[(0,0,1),(1,3,5)]),(3,[(0,0,1),(1,0,1)]),(3,[(0,0,1),(1,1,3)]),(3,[(1,0,1)]),(3,[(1,1,3),(1,0,1)]),(3,[(1,1,3),(1,0,1),(3,3,6)]),(3,[(1,0,1),(3,3,5)]),(3,[(1,1,3)]),(3,[(1,1,3),(0,0,5)]),(3,[(1,1,3),(1,0,5)]),(34,[]),(3,[(1,1,3),(1,2,5)]),(3,[(1,1,3),(1,1,2),(3,3,6)]),(3,[(1,1,3),(1,0,5),(3,3,6)])]
set_option maxRecDepth 16384 in
def cap_cuts : List CutV := cap_C.map (mkCut true cap_Z)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_cuts_ok : ∀ x ∈ cap_cuts, CutP true stop_R stop_T x := cutsGood cap_Z_ok (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_CP : List Nat := [1,4087,4094,2,2178,3053,2291,877,1617,276,2214,3949,321,1739,2633,2669,292,967,2763,2746,2247,327,971,1624,2084,2050,792,2702,782,974,2212,36,13250688,11853888,5529664,2949573,12235392,12984384,2991108,1859648,267268,10371296,10105220,10371136,1595680,10104964,12124548,11933956,11935808,11862404,925760,2990208,4481088,10362944,267296,10367104]
set_option maxRecDepth 16384 in
def cap_CH : List Nat := [888896,2462720,265248,13914176,2987040,4213024,6310176,10103044,12231044,12231300,10367364,2987008,897152,264452,925824,2987076,2987524,12198016,3721476,10285444,1857796,806976,9571362,2995360,6049856,12033056,2986048,13504576,262532,12033058,14028864,4591680,2986372,1855876,15315332,263428,15343744,2994564,2995332,11916548,10103840,10367104]
set_option maxRecDepth 16384 in
def cap_H : List (List Nat) := [[36,19,21,3,15,64,28,9,55,24,68,11,14,12,17,10],[18,50,1,20,0,35,26,59,73,13,23,6,89,34,119,7],[27,70,117,81,16,93,77,4,67,112,22,62,2,122,101,40],[33,95,96,146,105,41,60,99,69,88,5,100,113,52,144,84],[43,56,53,111,45,72,128,145,42,131,44,135,114,90,109,1318],[31,3076,98,150,2698,54,2408,48,215,32,2861,173,181,179,229,743],[813,94,4501,1054,2946,180,196,222,227,228,232,230,108,178,177,38],[199,211,504,8,168,175,182,184,268,206,214,224,233,231,239,272],[273,121,367,1248,1153,57,130,185,201,198,212,257,255,217,225,270],[345,294,322,330,442,368,387,126,49,174,176,258,183,186,252,189],[202,207,261,256,253,234,226,240,241,262,274,269,266,288,286,329],[287,344,324,332,334,333,347,352,348,385,350,351,426,37,260,187],[188,205,251,190,193,200,195,203,210,237,254,236,243,245,246,503],[263,264,271,276,275,284,285,413,291,292,428,302,315,316,323,437],[375,341,354,409,358,376,359,386,390,432,369,429,431,473,489,110],[103,508,46,585,2551,66,78,250,259,192,197,191,208,209,216,213],[221,235,220,223,242,277,279,281,280,326,325]]
theorem capStep {D D' : List EntM} (hD : LevelM cap_T D) (hs : List Nat) (h : loopM cap_T cap_cuts D cap_CH cap_CP D' hs = true) : LevelM cap_T D' := loopM_ok cap_T64 cap_raw cap_cuts_ok hD D' hs h
set_option maxRecDepth 16384 in
def cap_WS : List (List Nat) := [[w0,w1,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15],[w16,w17,w18,w19,w20,w21,w22,w23,w24,w25,w26,w27,w29,w28,w30,w31],[w33,w32,w34,w36,w38,w37,w35,w39,w40,w41,w43,w42,w44,w45,w46,w50],[w48,w49,w47,w52,w51,w53,w54,w56,w55,w60,w59,w57,w58,w63,w62,w61],[w66,w65,w64,w68,w67,w72,w71,w69,w70,w75,w74,w73,w82,w83,w81,w80],[w79,w78,w76,w77,w95,w92,w90,w94,w91,w89,w93,w87,w88,w100,w101,w98],[w99,w96,w97,w117,w118,w116,w114,w115,w112,w108,w113,w109,w110,w85,w107,w111],[w106,w127,w128,w125,w126,w122,w124,w121,w123,w149,w150,w151,w143,w144,w145,w146],[w142,w147,w148,w102,w139,w140,w141,w137,w138,w192,w193,w185,w186,w187,w188,w189],[w190,w191,w177,w178,w182,w180,w183,w184,w169,w170,w172,w179,w176,w181,w175,w174],[w167,w168,w160,w171,w173,w163,w165,w164,w157,w158,w161,w162,w166,w159,0xaa008e0eaa008e0e,0xaa00a000aa00a222],[0xff00c000ff00f030,0xaaaaa0a0aaaaaaaa,0xffffccccfffffcfc,0xaa00aa0aaa008a0a,0xaa008800aa008f0f,0xf0f0f0f0f0f0cfcf,12336,0xff00f000ff00f333,0xffffc0c0fffff0f0,0xf0f0f0f0f0f0ffff,0xfffff0f0ffffffff,0xff00ce00ff00ce00,0xff00ce0aff00ce0a,0xff00cf00ff00cc00,0xff00cf0fff00cc00,0xff00ff0fff00cf0f],[0xf0f55557f7f,0x1f1f00003f3f,0xf0f0c0c0f0f0cfcf,0x30f0000030f,0xaaaa8f8faaaa8f8f,0xfffffcf000000000,0xffffffffffff0f0f,0xf0f0f0f0f0f0f3f3,0xa0a0a0a0a0a00000,0xfaf0faf0aa00aa00,0xf0f0f0f0a000a000,0xfaf0faf000000000,0xfaf0faf0f0f0f0f0,0xffffffffa000a000,0xaaaaa0a0aaaa0000,0xfcfcfcfcfcfccccc],[0xffffa8a8ffffa8a8,0xffffaaaaffff8888,0xffffaaaaffffa0a0]]
def cap_d_4 : List EntM := decD cap_WS 256 4 [0x3016284d,0x2c159045,0x2c30f825,0x322c0425,0x8159591,0x2c140595,0x814c2bd,0x2c300511,0x814c111]
set_option maxHeartbeats 0 in
theorem cap_l_4 : LevelM cap_T cap_d_4 := capStep (LevelM_nil cap_T) (decHints cap_H 0 []) (by decide +kernel)
def cap_d_5_0 : List EntM := decD cap_WS 256 5 [0x301404944d,0x81412284d,0x581004384d,0x30140e304d,0x58281c044d,0x301484044d,0x301554044d,0x581028044d,0x305828044d,0xb81428044d,0x301634044d,0x301638044d,0x5810e0044d,0x581034044d,0x581080044d]
set_option maxHeartbeats 0 in
theorem cap_l_5_0 : LevelM cap_T cap_d_5_0 := capStep cap_l_4 (decHints cap_H 4 [0xb4f02fb4f02f]) (by decide +kernel)
def cap_d_5_1 : List EntM := decD cap_WS 256 5 [0x581070044d,0x2c14049445,0x8159045,0x81412c045,0x81435c845,0x2c140dc845,0x8142a3c45,0x3c14840445,0x2c14840445,0x816c40445,0x2c15540445,0x2c58280445,0xd814280445,0x2dcc280445,0x2c15e80445]
set_option maxHeartbeats 0 in
theorem cap_l_5_1 : LevelM cap_T cap_d_5_1 := capStep cap_l_4 (decHints cap_H 5 [0xe5f0033f23f]) (by decide +kernel)
def cap_d_5_2 : List EntM := decD cap_WS 256 5 [0x2c15ec0445,0x14100ec8c5,0x16cc0c04c5,0x3014840455,0x5810e00455,0x5810340455,0x3014280559,0x58100c0559,0x8148404fd,0x2c142804fd,0x8141110ad,0x30840424a1,0x2c30049425,0x814c09425,0x814c24025]
set_option maxHeartbeats 0 in
theorem cap_l_5_2 : LevelM cap_T cap_d_5_2 := capStep cap_l_4 (decHints cap_H 8 [0x12fa2ff5f12fe5f,303]) (by decide +kernel)
def cap_d_5_3 : List EntM := decD cap_WS 256 5 [0x2c0810f825,0x814c0f825,0x300814f825,0xe808108825,0x8c08825,0x81412d025,0x300834c825,0x2c300cc825,0x8c100e4425,0x918840425,0x8b8840425,0x303c840425,0x2c30840425,0x2c31540425,0x2cb8280425]
set_option maxHeartbeats 0 in
theorem cap_l_5_3 : LevelM cap_T cap_d_5_3 := capStep cap_l_4 (decHints cap_H 9 [0xe4a3fb4f012fa3f,17392]) (by decide +kernel)
def cap_d_5_4 : List EntM := decD cap_WS 256 5 [0x30d8280425,0x2c31340425,0x8122c0425,0x2c311c0425,0x32480c0425,0x8d180c0425,0x2c1004386d,0x2c281c046d,0x2c1028046d,0x2c3028046d,0x3c10e0046d,0x2c10e0046d,0x3c1034046d,0x2c1034046d,0x2c1080046d]
set_option maxHeartbeats 0 in
theorem cap_l_5_4 : LevelM cap_T cap_d_5_4 := capStep cap_l_4 (decHints cap_H 3 [0xf5fa3ff5f]) (by decide +kernel)
def cap_d_5_5 : List EntM := decD cap_WS 256 5 [0x2c1070046d,0xd8100c046d,0x8141006d5,0x818219591,0x8140595,0x8141110f9,0x81410c911,0x2c08100511,0x3008140511,0x814c105,0x1410292805,0x14100ed805,0x1538102805,0x15f0102805]
set_option maxHeartbeats 0 in
theorem cap_l_5_5 : LevelM cap_T cap_d_5_5 := capStep cap_l_4 (decHints cap_H 10 [0x2f12f23f0033f33f,0x22fa2fa2f1]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_5 : List EntM := ((cap_d_5_0 ++ (cap_d_5_1 ++ cap_d_5_2)) ++ (cap_d_5_3 ++ (cap_d_5_4 ++ cap_d_5_5)))
set_option maxRecDepth 16384 in
theorem cap_l_5 : LevelM cap_T cap_d_5 := (LevelM_append (LevelM_append cap_l_5_0 (LevelM_append cap_l_5_1 cap_l_5_2)) (LevelM_append cap_l_5_3 (LevelM_append cap_l_5_4 cap_l_5_5)))
def cap_d_6_0 : List EntM := decD cap_WS 256 6 [0x8141004944d,0x30141004384d,0x30140c04984d,0x814100e304d,0x3014281c044d,0x58100c1c044d,0x14102848044d,0x107c0c48044d,0x14100ccc044d,0x30142820044d,0x58100c20044d,0x8141084044d,0x8141154044d,0x14401028044d,0x68141028044d]
set_option maxHeartbeats 0 in
theorem cap_l_6_0 : LevelM cap_T cap_d_6_0 := capStep cap_l_5 (decHints cap_H 17 [0xf02fa3f02f02fcbf,0x3db3f06f33f33ff5,0xf38f22f23fb4fdbf,179]) (by decide +kernel)
def cap_d_6_1 : List EntM := decD cap_WS 256 6 [0x5c141028044d,0x15c141028044d,0x30141028044d,0x30081428044d,0x301428044d,0x2c301428044d,0x8141234044d,0x8141238044d,0x30141034044d,0x8141080044d,0x30141080044d,0x30141070044d,0x40107c0c044d,0x30147c0c044d,0x3015600c044d]
set_option maxHeartbeats 0 in
theorem cap_l_6_1 : LevelM cap_T cap_d_6_1 := capStep cap_l_5 (decHints cap_H 21 [0x23f02fc3fa2fcdcd,0xfc3fe5f16f22f12f,0x58f22f48fcd26f23,0x22f23f13d]) (by decide +kernel)
def cap_d_6_2 : List EntM := decD cap_WS 256 6 [0x58100c044d,0x1458100c044d,0x858100c044d,0x3058100c044d,0x2c58100c044d,0xb814100c044d,0x16414100c044d,0xec14100c044d,0x8c14100c044d,0x19814100c044d,0x30164c0c044d,0x14100c04c6dd,0x814049445,0x818219045,0x2c1410043845]
set_option maxHeartbeats 0 in
theorem cap_l_6_2 : LevelM cap_T cap_d_6_2 := capStep cap_l_5 (decHints cap_H 37 [0x1c4fa2fa3f1880df,0xb3f58f148f12f26f,0x68fbc016ff5f0e3d,0xa78f46f1e0a36f0a,0x46f8ca88f8ca008c]) (by decide +kernel)
def cap_d_6_3 : List EntM := decD cap_WS 256 6 [0x2c140c049845,0x8140dc845,0x81428046045,0x814100e3c45,0x81428046445,0x2c14281c0445,0x81484200445,0x2c1428200445,0x814840445,0x300814840445,0x2c1410280445,0x81440280445,0x81458280445,0x9cc14280445,0x3c0814280445]
set_option maxHeartbeats 0 in
theorem cap_l_6_3 : LevelM cap_T cap_d_6_3 := capStep cap_l_5 (decHints cap_H 24 [0xf098febfa1b1b46f,0xfb8f2c0df702dfa8,0x680dfb2f1e0680d,0xd4f02c0dfd3f53f0,0]) (by decide +kernel)
def cap_d_6_4 : List EntM := decD cap_WS 256 6 [0x2c0814280445,0x3c14280445,0x2c3014280445,0x2c14280445,0x815e80445,0x815ec0445,0x3c1410340445,0x2c1410340445,0x815d0340445,0x81412e00445,0x2c1410800445,0x2c1410700445,0x3c147c0c0445,0x2c147c0c0445,0x816e40c0445]
set_option maxHeartbeats 0 in
theorem cap_l_6_4 : LevelM cap_T cap_d_6_4 := capStep cap_l_5 (decHints cap_H 39 [0x8f053fcdb8fa0e60,0x1be4fb2f46f0d4fc,0x432df01b056f001b,0xfb8fc8ffbf88f2da,0xfe4fcd00cf0ebfb2,733112]) (by decide +kernel)
def cap_d_6_5 : List EntM := decD cap_WS 256 6 [0x816500c0445,0x2c15600c0445,0x2c58100c0445,0xd814100c0445,0x2dcc100c0445,0x2c15d00c0445,0x14100c4804c5,0x14100ccc04c5,0x58100c2004c5,0x14100ee804c5,0x1440100c04c5,0x1458100c04c5,0x2ec14100c04c5,0x3c14100c04c5,0x2c14100c04c5]
set_option maxHeartbeats 0 in
theorem cap_l_6_5 : LevelM cap_T cap_d_6_5 := capStep cap_l_5 (decHints cap_H 15 [0x8fd4fa8f53fe4fbc,0xcc0df0377df056f9,0x699df00]) (by decide +kernel)
def cap_d_6_6 : List EntM := decD cap_WS 256 6 [0x81410049455,0x58181c043855,0x5818e01c0455,0x81410840455,0x144010280455,0x300814280455,0x303c14280455,0x3014280455,0x301410340455,0x81410800455,0x30147c0c0455,0x58100c0455,0x1458100c0455,0x8c14100c0455,0x81410280559]
set_option maxHeartbeats 0 in
theorem cap_l_6_6 : LevelM cap_T cap_d_6_6 := capStep cap_l_5 (decHints cap_H 23 [0x76fe3f66fd0fadda,0xe3f11cfe3f6e3fa6,0x2cf31cf166f6a1]) (by decide +kernel)
def cap_d_6_7 : List EntM := decD cap_WS 256 6 [0x3014100c0559,0x81410280569,0x814402804fd,0x8142804fd,0x814103404fd,0x8147c0c04fd,0x2c14100c04fd,0x81410280579,0x810209424ad,0x814109424ad,0x8108824ad,0x8141104ad,0x3028200424a1,0x810840424a1,0x3014280424a1]
set_option maxHeartbeats 0 in
theorem cap_l_6_7 : LevelM cap_T cap_d_6_7 := capStep cap_l_5 (decHints cap_H 35 [0xf4f63fa1b6d8f2cf,0xfac40dff4f63f63f,0x2f04004cf3cfc40d,0xdf005fbc4045cfc,0x4fcdf3fd2f6cf086,62459]) (by decide +kernel)
def cap_d_6_8 : List EntM := decD cap_WS 256 6 [0x3010340424a1,0x307c0c0424a1,0x58100c0424a1,0x8c100c0424a1,0x14100c046ca1,0x6814102804a1,0x6808103404a1,0x3c0810049425,0x2c0810049425,0x300814049425,0x81410ca4025,0x8102004f825,0x8141004f825,0x814101cf825,0x8141020f825]
set_option maxHeartbeats 0 in
theorem cap_l_6_8 : LevelM cap_T cap_d_6_8 := capStep cap_l_5 (decHints cap_H 25 [0xf3fe8ff3f43fcd,0x1f015fa3dee0dfbc,0x25f0f8fd1f086fd,1712]) (by decide +kernel)
def cap_d_6_9 : List EntM := decD cap_WS 256 6 [0x81020f825,0x8141028f825,0x814111cf825,0x81410f825,0x81020051025,0x81410051025,0x81048048825,0x84010048825,0x680810048825,0xe808181c8825,0x93c1c8825,0x8192c8825,0x81410c83825,0x81021403825,0x81411403825]
set_option maxHeartbeats 0 in
theorem cap_l_6_9 : LevelM cap_T cap_d_6_9 := capStep cap_l_5 (decHints cap_H 37 [0xf002db4f2d6011ef,0x7cf00bd0dfb4f096,0xdf4cfc40dfad0df,0x6b025cf226b440c4,0x6b40bc0c2f082c2f]) (by decide +kernel)
def cap_d_6_10 : List EntM := decD cap_WS 256 6 [0x85810043825,0x2c3010043825,0xe80810203825,0x8c0203825,0x814c0103825,0xe80814103825,0x814c03825,0x2c300c049825,0x814c00c9825,0x8103420c825,0x8141028c825,0x8141134c825,0x8bc1034c825,0x8141034c825,0x81034c825]
set_option maxHeartbeats 0 in
theorem cap_l_6_10 : LevelM cap_T cap_d_6_10 := capStep cap_l_5 (decHints cap_H 38 [0x4a7011ef440d1f00,0x45cf2b4003cf2bbc,0xc2f4025f4405fbc4,0xb043f2e03cfd1f40,20230]) (by decide +kernel)
def cap_d_6_11 : List EntM := decD cap_WS 256 6 [0x2c08100cc825,0x814c00cc825,0x3008140cc825,0x300828046025,0x8111c046025,0x8c0100c6025,0xe808100c6025,0x8c00c6025,0x814100e4425,0x810357c0425,0x858281c0425,0x2c30281c0425,0x81084480425,0x2c1028480425,0x81070480425]
set_option maxHeartbeats 0 in
theorem cap_l_6_11 : LevelM cap_T cap_d_6_11 := capStep cap_l_5 (decHints cap_H 29 [0x5f04f16b025f35f0,0xf2b46b006b014f03,0x6b6b0c2f00e45c,0xf2fe2f]) (by decide +kernel)
def cap_d_6_12 : List EntM := decD cap_WS 256 6 [0x8c100c480425,0x81034a40425,0x81034cc0425,0x8c100ccc0425,0x2c100ccc0425,0x300884200425,0x2c3028200425,0x81029200425,0x81034d00425,0x81035000425,0x84010840425,0x680810840425,0x3c0810840425,0x2c0810840425,0x300814840425]
set_option maxHeartbeats 0 in
theorem cap_l_6_12 : LevelM cap_T cap_d_6_12 := capStep cap_l_5 (decHints cap_H 7 [0x3f03f32fe2f32f00,0]) (by decide +kernel)
def cap_d_6_13 : List EntM := decD cap_WS 256 6 [0x3008840425,0x2c0811540425,0x3c4010280425,0x2c4010280425,0xa5410280425,0x85810280425,0x91410280425,0xd80810280425,0x3c6810280425,0x2c6810280425,0x2c5c10280425,0x2d5c10280425,0x2c3010280425,0x814c0280425,0x81518280425]
set_option maxHeartbeats 0 in
theorem cap_l_6_13 : LevelM cap_T cap_d_6_13 := capStep cap_l_5 (decHints cap_H 18 [0xf3e0f2f624f00f3f,0x3cf00cd099dfcd14,0xd2f06b]) (by decide +kernel)
def cap_d_6_14 : List EntM := decD cap_WS 256 6 [0x81530280425,0x300858280425,0x8b814280425,0x303c14280425,0x2c3014280425,0x303c08280425,0x2c3008280425,0x303c280425,0x2c30280425,0x814c2f00425,0x81412f40425,0x8151af80425,0x2c0811340425,0x300815340425,0x81412fc0425]
set_option maxHeartbeats 0 in
theorem cap_l_6_14 : LevelM cap_T cap_d_6_14 := capStep cap_l_5 (decHints cap_H 26 [0x3fcd32ff2fe2f0e0,0xf024fd1f09fa2d00,0xd2f06bc40df06b25,0xa6f0a6f0]) (by decide +kernel)
def cap_d_6_15 : List EntM := decD cap_WS 256 6 [0x2c08111c0425,0x3008151c0425,0x85810e00425,0xa5810340425,0x91810340425,0x8dc10340425,0x85810340425,0x8b410340425,0x94410340425,0x8b810340425,0xe80810340425,0x19c0810340425,0x1980810340425,0x303c10340425,0x2c3010340425]
set_option maxHeartbeats 0 in
theorem cap_l_6_15 : LevelM cap_T cap_d_6_15 := capStep cap_l_5 (decHints cap_H 23 [0xcfb4f09f6cfad0df,0xe2f1e0d2f4009f07,0x3f032f06b5cf440,0]) (by decide +kernel)
def cap_d_6_16 : List EntM := decD cap_WS 256 6 [0x8c0340425,0x918340425,0x3008bc340425,0x85810800425,0x3c0810800425,0x2c0810800425,0x2c3010800425,0x84010700425,0x680810700425,0x2c3010700425,0x9187c0c0425,0x8b87c0c0425,0x303c7c0c0425,0x2c307c0c0425,0x2c31600c0425]
set_option maxHeartbeats 0 in
theorem cap_l_6_16 : LevelM cap_T cap_d_6_16 := capStep cap_l_5 (decHints cap_H 24 [0x3fd2f406bc2f00e4,0x24f0cd0e04004f4,0x3f32fe2fee0dfd2f,9456]) (by decide +kernel)
def cap_d_6_17 : List EntM := decD cap_WS 256 6 [0xa48100c0425,0xa5c100c0425,0x8c40100c0425,0xa60100c0425,0x3c58100c0425,0x8c58100c0425,0x2c58100c0425,0x2cb8100c0425,0x8c68100c0425,0x2d64100c0425,0x30d8100c0425,0x2cec100c0425,0x8c3c100c0425,0x1988c100c0425,0x2c8c100c0425]
set_option maxHeartbeats 0 in
theorem cap_l_6_17 : LevelM cap_T cap_d_6_17 := capStep cap_l_5 (decHints cap_H 13 [0xdf14f0f2f3e0e8f0,0xb6f00b62]) (by decide +kernel)
def cap_d_6_18 : List EntM := decD cap_WS 256 6 [0x2d98100c0425,0x2c30bc0c0425,0x81413000425,0x3c181c04386d,0x8141004386d,0x8100c04606d,0x814281c046d,0x3c18e01c046d,0x2c100c1c046d,0x810e020046d,0x8103420046d,0x8c100c20046d,0x2c100c20046d,0x8141028046d,0x30081428046d]
set_option maxHeartbeats 0 in
theorem cap_l_6_18 : LevelM cap_T cap_d_6_18 := capStep cap_l_5 (decHints cap_H 20 [0xfa08cfe8fa6f35f0,0xfc6f802df9f0df34,0x2df3d29f19fc6f19,0x802df9cfd6f80]) (by decide +kernel)
def cap_d_6_19 : List EntM := decD cap_WS 256 6 [0x81410e0046d,0x8141034046d,0x8141080046d,0x3c58100c046d,0x2c58100c046d,0x3c14100c046d,0x8c14100c046d,0x2c14100c046d,0x2c08100c046d,0x3c100c046d,0x2c30100c046d,0x2c100c046d,0x814100c0705,0x81428056d,0x814100c0709]
set_option maxHeartbeats 0 in
theorem cap_l_6_19 : LevelM cap_T cap_d_6_19 := capStep cap_l_5 (decHints cap_H 29 [0x9f17f0df39f4f0df,0xd3d29f14f0df13d1,0x9cf6a1660df39f13,0xf34f11880df7f0df,0x1b8f0dfd6]) (by decide +kernel)
def cap_d_6_20 : List EntM := decD cap_WS 256 6 [0x2c30140496,0x818200595,0x81410200511,0x814100511,0x2c5810043a,0x8153c1d05,0x818212d05,0x814192d05,0x2c58281c06,0x814100f0c05,0x14100d284805,0x14100d2805,0x814100d2805,0x14100da005,0x8b8148406]
set_option maxHeartbeats 0 in
theorem cap_l_6_20 : LevelM cap_T cap_d_6_20 := capStep cap_l_5 (decHints cap_H 40 [0xa0e078f02f46fd1f,0x86f3e096f00a36f0,0x2505f58a3f34f15f,0x7df33fc6f505f585,0x63fe2f464406f437]) (by decide +kernel)
def cap_d_6_21 : List EntM := decD cap_WS 256 6 [0x303c148406,0x2c30148406,0x2c30155406,0x2c58102806,0x2c30582806,0x2cb8142806,0x30d8142806,0x3c5810e006,0x2c5810e006,0x3c58103406,0x2c58103406,0x2c58108006,0x2c58107006,0x153840100c05,0x1538100c05]
set_option maxHeartbeats 0 in
theorem cap_l_6_21 : LevelM cap_T cap_d_6_21 := capStep cap_l_5 (decHints cap_H 35 [0xfb2f03fb8fe3f32f,0x2fd6f22fe4f24f23,0xf4ff2f12f53f9cfa,0xf19fa8f2cf14fb3f,0x1cf29fc4f4f0df66,0xdf48f7f0df26f39f,0x438f458f8f0]) (by decide +kernel)
def cap_d_6_22 : List EntM := decD cap_WS 256 6 [0x81538100c05,0x15f0100c05,0xd858100c06]
set_option maxHeartbeats 0 in
theorem cap_l_6_22 : LevelM cap_T cap_d_6_22 := capStep cap_l_5 (decHints cap_H 5 [0xd8f9f0df476f4]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_6 : List EntM := ((((cap_d_6_0 ++ cap_d_6_1) ++ (cap_d_6_2 ++ (cap_d_6_3 ++ cap_d_6_4))) ++ ((cap_d_6_5 ++ (cap_d_6_6 ++ cap_d_6_7)) ++ (cap_d_6_8 ++ (cap_d_6_9 ++ cap_d_6_10)))) ++ (((cap_d_6_11 ++ (cap_d_6_12 ++ cap_d_6_13)) ++ (cap_d_6_14 ++ (cap_d_6_15 ++ cap_d_6_16))) ++ ((cap_d_6_17 ++ (cap_d_6_18 ++ cap_d_6_19)) ++ (cap_d_6_20 ++ (cap_d_6_21 ++ cap_d_6_22)))))
set_option maxRecDepth 16384 in
theorem cap_l_6 : LevelM cap_T cap_d_6 := (LevelM_append (LevelM_append (LevelM_append (LevelM_append cap_l_6_0 cap_l_6_1) (LevelM_append cap_l_6_2 (LevelM_append cap_l_6_3 cap_l_6_4))) (LevelM_append (LevelM_append cap_l_6_5 (LevelM_append cap_l_6_6 cap_l_6_7)) (LevelM_append cap_l_6_8 (LevelM_append cap_l_6_9 cap_l_6_10)))) (LevelM_append (LevelM_append (LevelM_append cap_l_6_11 (LevelM_append cap_l_6_12 cap_l_6_13)) (LevelM_append cap_l_6_14 (LevelM_append cap_l_6_15 cap_l_6_16))) (LevelM_append (LevelM_append cap_l_6_17 (LevelM_append cap_l_6_18 cap_l_6_19)) (LevelM_append cap_l_6_20 (LevelM_append cap_l_6_21 cap_l_6_22)))))
def cap_d_7_0 : List EntM := decD cap_WS 256 7 [0x814100c05a5,0x8141004384d,0x814100c04984d,0x814100c04644d,0x180ca41c044d,0x180ccc1c044d,0x81410281c044d,0xdc180c1c044d,0x3014100c1c044d,0x814100cf0044d,0x14100c48044d,0x814100c48044d,0x814102820044d,0x8107c0c20044d,0x3014100c20044d]
set_option maxHeartbeats 0 in
theorem cap_l_7_0 : LevelM cap_T cap_d_7_0 := capStep cap_l_6 (decHints cap_H 61 [0x1e402f2e41b41e1b,0xf043df2cf02f4e5f,0xddb1913d3d8191a3,0xd3d811833f58f3d3,0xfd8f2e1df23f33f3,0x44e1df3e1df4768d,0x5e1dfa2f422f1cf4,0xe0fa2f491fb3f22f,0x6fe0fb3f12f768df,1]) (by decide +kernel)
def cap_d_7_1 : List EntM := decD cap_WS 256 7 [0x8141028044d,0x2c08141028044d,0x8141034044d,0x8141070044d,0x814107c0c044d,0x81410e40c044d,0x81411600c044d,0x8164c100c044d,0x1440100c044d,0x81440100c044d,0x680814100c044d,0x5c0814100c044d,0x300814100c044d,0x6814100c044d,0x5c14100c044d]
set_option maxHeartbeats 0 in
theorem cap_l_7_1 : LevelM cap_T cap_d_7_1 := capStep cap_l_6 (decHints cap_H 61 [0xf46fc3f02f48fb8f,0x8fc4f26febf0cf88,0xc4f2e4b2fc3f1e49,0xfd4f63fc3f1453f4,0xdff5f56f63fc4fa8,0x5f1df44f4f4cf2c0,0xa8f1cf426f46f1df,0xf0e468ffbf0cf49f,0x8858f88184f4f448,2253]) (by decide +kernel)
def cap_d_7_2 : List EntM := decD cap_WS 256 7 [0x3014100c044d,0x2c3014100c044d,0x81820049445,0x81410043845,0x8140c049845,0x8180c21c845,0x814100c046045,0x8182820046445,0x814100c046445,0x814281c0445,0x2c14100c1c0445,0x3c081828200445,0x3c1828200445,0x9f428200445,0x81428200445]
set_option maxHeartbeats 0 in
theorem cap_l_7_2 : LevelM cap_T cap_d_7_2 := capStep cap_l_6 (decHints cap_H 113 [0xcda3fe5ff4f4cfcd,0xfd4fe4fb2febf88f,0x53f98fc8fe3fcc0d,0xad1df0a63f66f56f,0xea0ad1f0a1e0aa,0xa1ba25f4e0d1f0e,0xe0304df010d1f0e,0xd0df8c1a0e7ad0df,0xcfbf2df78f008c1b,0x1b00e1bc2f1c2f7,0x8cf8cf01b01b01b0,0xa6f860df6a1e6f2f,0xdf31f7a02df860df,0xfdf11efcf11ef212,0xd6a02e61b66aa22d,0x35f04fa6ff2f662]) (by decide +kernel)
def cap_d_7_3 : List EntM := decD cap_WS 256 7 [0x819e8200445,0x819ec200445,0x8141034200445,0xa50180c200445,0x8147c0c200445,0x2c14100c200445,0x81410280445,0x814280445,0x300814280445,0x81410340445,0x30081410340445,0x81410800445,0x8147c0c0445,0x3008147c0c0445,0x814e40c0445]
set_option maxHeartbeats 0 in
theorem cap_l_7_3 : LevelM cap_T cap_d_7_3 := capStep cap_l_6 (decHints cap_H 120 [0xf8c7001e8f0100e7,0xf31fa823df07212d,0x1ef8c6ee0df8c63c,0x11efbc004f34f760,0x29f7601ef8f0dfdf,0xf35f768dfe0f004f,0xb01b001b000e1be0,0x1bee0df2d01be2f1,0x2f07cf0d1f0e024f,0xf32f71f02db6f00c,0xd2f1baa1b1b09f14,0xe0d6f9cf1b03f6cf,0x1b0d2fc6f0e0b6f2,0x19f0e071f1b0e00e,0xf39f010b6f2e01bc,0xf011008f0dfbc0d2,0x7e5df17e5d]) (by decide +kernel)
def cap_d_7_4 : List EntM := decD cap_WS 256 7 [0x300814e40c0445,0x81440100c0445,0x81458100c0445,0x9cc14100c0445,0x3c0814100c0445,0x2c0814100c0445,0x3c14100c0445,0x2c3014100c0445,0x2c14100c0445,0x815d00c0445,0x58180c201c04c5,0x14100c2004c5,0x814100c2004c5,0x8c14100c2004c5,0x14100c04c5]
set_option maxHeartbeats 0 in
theorem cap_l_7_4 : LevelM cap_T cap_d_7_4 := capStep cap_l_6 (decHints cap_H 89 [0x1bcbf0e003f132f0,0xff2f036f0024f5cf,0x607e5df014f17e5d,0x9f34fa6f62daa611,0xcd0cbf19f6cfcd12,0xdad0df25f036f96f,0xf4f0dfc6f09fe2fc,0xf1baa1b1b9f0df39,0xdfd6fe8f1b0bd0d,0x5ff3f0086f96f17f,0xff8f7e0ef11efbc0,0x86f0e6f15f91f76,0xce038ff3f00bc1e]) (by decide +kernel)
def cap_d_7_5 : List EntM := decD cap_WS 256 7 [0x814100c04c5,0x8c0814100c04c5,0x8c14100c04c5,0x814100c0581,0x818201c049455,0x8101820049455,0x18a41c043855,0x81410043855,0x26418201c3855,0x81822683855,0x814100c049855,0x81410281c0455,0x58180c1c0455,0x14100c480455,0x10180ca40455]
set_option maxHeartbeats 0 in
theorem cap_l_7_5 : LevelM cap_T cap_d_7_5 := capStep cap_l_6 (decHints cap_H 82 [0xe0bc0e6f06f7e0bc,0x41b431b1be6fdbf8,0x9fa0e8dda8a59fa4,0x285524a1e459f446,0x5e49df2522050df5,0x66a043dfa59f5228,0x3df6f3d33d69f1e1,0x46646e1df34901df,0x6f6f3d3a133]) (by decide +kernel)
def cap_d_7_6 : List EntM := decD cap_WS 256 7 [0x10180ccc0455,0x30081828200455,0x5c1828200455,0x303c1828200455,0x301828200455,0x8141028200455,0x8101880200455,0xb0100c200455,0x81410280455,0x3c081410280455,0x81410340455,0x814107c0c0455,0x1440100c0455,0x300814100c0455,0x1a814100c0455]
set_option maxHeartbeats 0 in
theorem cap_l_7_6 : LevelM cap_T cap_d_7_6 := capStep cap_l_6 (decHints cap_H 63 [0x60fd3f6f6f3d3a13,0x60df07f0e6860dfa,0x4f0e645f860df6a8,0x62d17f59f6653514,0xe407fb01df45fd3f,0xf89f17f1479f17f0,0x64b01df473f14154,0x434644144fd3f1]) (by decide +kernel)
def cap_d_7_7 : List EntM := decD cap_WS 256 7 [0x5c14100c0455,0x303c14100c0455,0x3014100c0455,0x14100c2005ad,0x814100c0559,0x814100c05f9,0x8101828200569,0x814100c0569,0x81410043875,0x814100c046475,0x81410280475,0x81410340475,0x81410a80475,0x81440100c0475,0x8b414100c0475]
set_option maxHeartbeats 0 in
theorem cap_l_7_7 : LevelM cap_T cap_d_7_7 := capStep cap_l_6 (decHints cap_H 66 [0xa31e107f16186831,0x9f54f679f45f62da,0x1ef0ff11ef3f6f69,0x11df4acf44306002,0x64bcf46bcf0e0a46,0x1b0e00e1b2e402e4,0xebeb41b1beb401e4,4]) (by decide +kernel)
def cap_d_7_8 : List EntM := decD cap_WS 256 7 [0x1d40814100c0475,0x814bc0c0475,0x818282004fd,0x81440100c04fd,0x814100c04fd,0x814100c066d,0x81410280711,0x814100c046579,0x814100c0579,0x8181c8824ad,0x810203824ad,0x814103824ad,0x8100c209824ad,0x814100c9824ad,0x8100c6024ad]
set_option maxHeartbeats 0 in
theorem cap_l_7_8 : LevelM cap_T cap_d_7_8 := capStep cap_l_6 (decHints cap_H 112 [0xccf8c6a77443341b,0x1b2daa31b1dcf8c6,0x9f1b11dfa11dfccf,0xef002d1021ef404a,0x3021ef0acdf02021,0x204b9f4021ef442d,0x1dfe31df02f31df0,0x440b0b4027f002d3,0x7f5021ef4fcfecfa,0x47f741df40b0b443,0x4121df6c4841df2b,0xf3df34027f4057f4,0xfbf3dfc40df37f6b,0x4df44b0057fb41d,0xf55f751df4304df3,0x6b027f00e467]) (by decide +kernel)
def cap_d_7_9 : List EntM := decD cap_WS 256 7 [0x81028200424ad,0x81410280424ad,0x810340424ad,0x818201d04ad,0x814181d04ad,0x81028200424a1,0x30100c200424a1,0x81410280424a1,0x810340424a1,0x8107c0c0424a1,0x3014100c0424a1,0x680818341c04a1,0x680814100c04a1,0x6814100c04a1,0x814100c057025]
set_option maxHeartbeats 0 in
theorem cap_l_7_9 : LevelM cap_T cap_d_7_9 := capStep cap_l_6 (decHints cap_H 96 [0xd71df981df37f62d,0xdf4c9f044006b57f,0xdf820027f00e4891,0x5cb8df56021effd1,0x520e1df8252cb8df,0x4f05121df58ed1df,0xf221df5401ef62d6,0x1dfd81df0221df00,0xd9fa21dfb4f64fe7,0x4401fb0f400e4e9f,0xef43f4e91df291df,0x1dfd9f4b21df7021,0xd9f7a1dff9fbc052,0xfe9f11cd65f821df,0x21df721df65f521d,0x14a21df3e4b21dfb,107]) (by decide +kernel)
def cap_d_7_10 : List EntM := decD cap_WS 256 7 [0x8141028049025,0x81034049025,0x8141020049425,0x81020049425,0x81410049425,0x81004608825,0x818481c048825,0x840181c048825,0x6808181c048825,0x81020048825,0x81410048825,0x810048825,0x818201d403825,0x814181d403825,0x818a41c043825]
set_option maxHeartbeats 0 in
theorem cap_l_7_10 : LevelM cap_T cap_d_7_10 := capStep cap_l_6 (decHints cap_H 86 [0x601ef446b400b040,0xf831df0e0bd1df08,0x931dfac21df0e037,0xf0af5e057fcd1df0,0x20e46b4000e4d21d,0xe42af6b1af2a31df,0x1df404400e4045d0,0x1af40401e400e4a3,0x3e02af404427f404,0x5f6b141df0e04004,7]) (by decide +kernel)
def cap_d_7_11 : List EntM := decD cap_WS 256 7 [0x8dc181c043825,0x8141048043825,0x8401020043825,0x68081020043825,0x814bc10043825,0x8144010043825,0x68081410043825,0x5c081410043825,0x30081410043825,0x3c0810043825,0x2c0810043825,0xe80818201c3825,0x93c201c3825,0xe80814181c3825,0x8153c1c3825]
set_option maxHeartbeats 0 in
theorem cap_l_7_11 : LevelM cap_T cap_d_7_11 := capStep cap_l_6 (decHints cap_H 75 [0x1ef442b42ba31df0,0xdf400bc4141df540,0x5f2af442b1af0041,0xf02b000af802b047,0xe4c21df0e43af77,0xf1e4040d21df0e4a,0xecf5822fcf8b2077,0x22841dfd31df8b22,0x8e31df202ed1df6c,149493]) (by decide +kernel)
def cap_d_7_12 : List EntM := decD cap_WS 256 7 [0x818212c3825,0x814192c3825,0x81020050425,0x81410050425,0x3c08100c049825,0x2c08100c049825,0x3008140c049825,0x814100c04c825,0x814100c1cc825,0x814100c20c825,0x8100c20c825,0x814bc100cc825,0x814100cc825,0x814100c071425,0x814100c05d825]
set_option maxHeartbeats 0 in
theorem cap_l_7_12 : LevelM cap_T cap_d_7_12 := capStep cap_l_6 (decHints cap_H 100 [0xf58000e2fd1dfbc2,0xe20e1dfbc250e2ec,0x25047f58f31df200,0x121df3e400b0b6c4,0x1e45d4000b0b6cbc,0xdfa043dfac21df40,0x85f0043df04afd21,0x4085f0043df00af,0xf3006b043df041df,0xf97f1616ac40df87,0xf21df1c40df0f41d,0xf051df0a7f0351df,0xc251df451df0151d,0x6b0043df00c40dfb]) (by decide +kernel)
def cap_d_7_13 : List EntM := decD cap_WS 256 7 [0x8100c48046025,0x8102820046025,0x8141028046025,0x81028046025,0x81034046025,0x8bc100c046025,0x840100c046025,0x6808100c046025,0x5c08100c046025,0x3008100c046025,0xe808180c1c6025,0x93c0c1c6025,0x8180d2c6025,0x8102820046425,0x8103420046425]
set_option maxHeartbeats 0 in
theorem cap_l_7_13 : LevelM cap_T cap_d_7_13 := capStep cap_l_6 (decHints cap_H 69 [0xf6b3e02b4a31df2b,0x6af1e05af1e0651d,0x2e46b400b5d01e4,0xaf2b42b1af06b40e,0xb6b1df002b806b42,0xfd31df8b206af2b6,0x5f6b8e31df00e267,0x55f6b8f31df00e25,0x46b6861df6b]) (by decide +kernel)
def cap_d_7_14 : List EntM := decD cap_WS 256 7 [0x8141028046425,0x8141034046425,0x81034046425,0x914100c046425,0x2c08100c046425,0x8100c20054025,0x814100c054025,0x814100c057425,0x814100c05b025,0x8100c054825,0x818341d7c0425,0x8100c217c0425,0x814100d7c0425,0x81034481c0425,0x81870481c0425]
set_option maxHeartbeats 0 in
theorem cap_l_7_14 : LevelM cap_T cap_d_7_14 := capStep cap_l_6 (decHints cap_H 37 [0xf446b0671dff71df,0x41f08021ef2e0b7,0xb006b6b75f141df0,0x4304df440e00e406,0xfa61df0b7fb7f6b4,199]) (by decide +kernel)
def cap_d_7_15 : List EntM := decD cap_WS 256 7 [0x81834a41c0425,0x81834d01c0425,0x81835001c0425,0x3c0810281c0425,0x2c0810281c0425,0x814bc281c0425,0x300814281c0425,0x814111c1c0425,0x8dc18341c0425,0x8b418341c0425,0x94418341c0425,0xe80818341c0425,0x19c0818341c0425,0x93c341c0425,0x9fc341c0425]
set_option maxHeartbeats 0 in
theorem cap_l_7_15 : LevelM cap_T cap_d_7_15 := capStep cap_l_6 (decHints cap_H 40 [0x66a61df961df07af,0xdf0e0d51df0a71df,0xdf00231df0d7fd51,0x22691df591df0391,0xe28af891dfd31df,0x21efc9f6b0e31df0,0x58e91df58270]) (by decide +kernel)
def cap_d_7_16 : List EntM := decD cap_WS 256 7 [0x84010341c0425,0x680810341c0425,0x84018701c0425,0x680818701c0425,0x858100c1c0425,0x2c30100c1c0425,0x818352c0425,0x81836000425,0x8141029080425,0x5c081835080425,0x81035080425,0x814100d4c0425,0x2c08100cf00425,0x8103420480425,0x8141028480425]
set_option maxHeartbeats 0 in
theorem cap_l_7_16 : LevelM cap_T cap_d_7_16 := capStep cap_l_6 (decHints cap_H 49 [0xf4a1df8af0691df0,0xd51df030d7f5a1d,0x20c9f08f31df00e2,0x2002df805e91df58,0x8af800b0b00408,0xe7f4768df07b1df1,589695]) (by decide +kernel)
def cap_d_7_17 : List EntM := decD cap_WS 256 7 [0x8141034480425,0x81034480425,0x8107c0c480425,0x2c08100c480425,0x3c100c480425,0x2c100c480425,0x814100ca40425,0x814100ccc0425,0x8141084200425,0x81084200425,0x8401028200425,0x68081028200425,0x3c081028200425,0x2c081028200425,0x30081428200425]
set_option maxHeartbeats 0 in
theorem cap_l_7_17 : LevelM cap_T cap_d_7_17 := capStep cap_l_6 (decHints cap_H 53 [0xa31df46b4180df4,0x9db0ff7f791df00b,0xc7f161dff7f8a1df,0x8f3b1df0e4660e4,0x61df361df087af04,0xd61dff7f4e0ec05,0x5401ef6271df09af,0xfcafbaf008f66aaf,765850]) (by decide +kernel)
def cap_d_7_18 : List EntM := decD cap_WS 256 7 [0x300828200425,0x8141134200425,0x81134200425,0x814111c200425,0x8111c200425,0x8bc1034200425,0x8401034200425,0x68081034200425,0x5c081034200425,0x30081034200425,0x810a8200425,0x8141080200425,0x81080200425,0x81070200425,0x30087c0c200425]
set_option maxHeartbeats 0 in
theorem cap_l_7_18 : LevelM cap_T cap_d_7_18 := capStep cap_l_6 (decHints cap_H 63 [0xaf481df6a221df2d,0xdf1404df0b10ec0d,0xc031dfaf11ef0331,0x87f2d0bb4f431dfe,0xf70df1e4f70df004,0x91df7601ef47af84,0xb440b09af4361dfb,0x40b40b1a1df0ec00,0x9a1df04c7f40400e,39668]) (by decide +kernel)
def cap_d_7_19 : List EntM := decD cap_WS 256 7 [0xa70100c200425,0x858100c200425,0xec14100c200425,0x8c14100c200425,0xe808100c200425,0x8c08100c200425,0xec100c200425,0x8c100c200425,0x2c30100c200425,0x8c00c200425,0x9180c200425,0x8100d200425,0x814100cd00425,0x814100d000425,0x81410289c0425]
set_option maxHeartbeats 0 in
theorem cap_l_7_19 : LevelM cap_T cap_d_7_19 := capStep cap_l_6 (decHints cap_H 53 [0x61df4fcf1e0eaf4b,0x21efbc0048b1df1,0x4e0bc061a021ef09,0xf768df0095f461df,0xbf11ef440baf561d,0xe460e4646ecf2d4,0x61df4961df4861df,0xe0a03df83a]) (by decide +kernel)
def cap_d_7_20 : List EntM := decD cap_WS 256 7 [0x810349c0425,0x81410840425,0x810840425,0x814111c280425,0x81411dc280425,0x814bc10280425,0x8144010280425,0xa741410280425,0x8781410280425,0x68081410280425,0x5c081410280425,0x3c081410280425,0x15c081410280425,0x30081410280425,0x2c081410280425]
set_option maxHeartbeats 0 in
theorem cap_l_7_20 : LevelM cap_T cap_d_7_20 := capStep cap_l_6 (decHints cap_H 61 [0x4961dfeb04eb03e4,0x61df74f3e0370df0,0x61dfd9f2e0e61dfb,0x1dfb021efa5f9e0c,0x61df00a7f0b0e053,0x21df0e0371dfe7fb,0x71f00971dfc61dfa,0x1dfcafd61dfa71df,0xf71f1e5df064f027,0xc71df00471dfb71d,0xdfb5f0e61df571df,881]) (by decide +kernel)
def cap_d_7_21 : List EntM := decD cap_WS 256 7 [0x3c0810280425,0x2c0810280425,0x300814280425,0x814bc11340425,0x81411340425,0x814111c0425,0x814bc10340425,0x8bc10340425,0x8144010340425,0x84010340425,0x68081410340425,0x5c081410340425,0x30081410340425,0x87810340425,0x680810340425]
set_option maxHeartbeats 0 in
theorem cap_l_7_21 : LevelM cap_T cap_d_7_21 := capStep cap_l_6 (decHints cap_H 111 [0xdf62dc21dfaafb4f,0x971dfe81dfdaf481,0xfaf0b71df6bd21df,0x781df581dfc71df0,0x6af0afe9ff81df0,0xdf581dfb5fa5f74f,0xdf0097f081df781,0xdf1e0404df0b0037,0x1dfb4f00b81dfc81,0x51df731df631df13,0xe81dff81df1e00b6,0xdf04043f040051df,0xdf0b2e04151dff41,0xdf4a91df191dff91,0xb61df46b1af4180,0x11f44791df0b0f0b,0x1df0074f4391df80,0x591df03e4491dfc9,0xb2afb21df7021ef4,0xdf00b0b0fc61df46,2705]) (by decide +kernel)
def cap_d_7_22 : List EntM := decD cap_WS 256 7 [0x5c0810340425,0x3c0810340425,0x1b40810340425,0x300810340425,0x2c0810340425,0x81410a80425,0x81410800425,0x30081410800425,0x81410700425,0x810700425,0x2c0810700425,0x840107c0c0425,0x6808107c0c0425,0x3c08107c0c0425,0x2c08107c0c0425]
set_option maxHeartbeats 0 in
theorem cap_l_7_22 : LevelM cap_T cap_d_7_22 := capStep cap_l_6 (decHints cap_H 119 [0xdf4e43e04008af48,0xfcd40b91df40d61,0x21ef04041f00b4b,0xf0e0e15dfd021efc,0xa91df4521dff91d,0xdf3e42e0a5f0040e,0xb440b40c91dfe61,0xb00db1df400b0beb,0xdf0071f2a1df1e00,0xb000e40b0a1df3a1,0x401e44a1df4040b0,0xe040404005a1df40,0xdf406a1dffaf3e44,0xf8a1dfea1df9db61,0xfd61df14b1dfc61d,0xe61df49a1df48b1d,0x418f95f0]) (by decide +kernel)
def cap_d_7_23 : List EntM := decD cap_WS 256 7 [0x3008147c0c0425,0x30087c0c0425,0x2c0810e40c0425,0x2c0811600c0425,0x814c0100c0425,0x81658100c0425,0x81670100c0425,0x81518100c0425,0x2c08bc100c0425,0x81530100c0425,0x2c0840100c0425,0x3c40100c0425,0x2c40100c0425,0x814dc100c0425,0x81458100c0425]
set_option maxHeartbeats 0 in
theorem cap_l_7_23 : LevelM cap_T cap_d_7_23 := capStep cap_l_6 (decHints cap_H 66 [0x465fbc418f074f,0xaf00404df0a5f004,0x1df2b4ba1df95f0f,0x51dfc40dfb41df74,0x44191df1e0d71df7,0xa1df291df0e71df0,0x1df0b81df251df07,0xf71dff9fbb1dfcb,0x1df0e44a1df0bf0e,0xb1df4371df0e4627,0xf0491df080391df3,11037]) (by decide +kernel)
def cap_d_7_24 : List EntM := decD cap_WS 256 7 [0x858100c0425,0x300858100c0425,0x8b414100c0425,0x94414100c0425,0x8b814100c0425,0xe80814100c0425,0x1640814100c0425,0x19c0814100c0425,0xec0814100c0425,0x8c0814100c0425,0x1980814100c0425,0xec14100c0425,0x303c14100c0425,0x8c14100c0425,0x2c3014100c0425]
set_option maxHeartbeats 0 in
theorem cap_l_7_24 : LevelM cap_T cap_d_7_24 := capStep cap_l_6 (decHints cap_H 77 [0xf6b3af721dfa60df,0xb1df00091df0571d,0xa1df0081df001,0x7f81691df44591df,0xdf9d8a1df0791dfe,0xdf67f841df2b43b1,0x8af81bf4af004891,0xfea1df0047b1df08,0xa91dfa51df149d95,0x1df4e0bc9dbb1df0,0xd9a1dfb91dfcaf7b,0xf1b1df8e0bc0eafc,0x1df18fc91dfb5f95,43]) (by decide +kernel)
def cap_d_7_25 : List EntM := decD cap_WS 256 7 [0x914100c0425,0xa04100c0425,0x3c6808100c0425,0x2c6808100c0425,0xd808100c0425,0x2c5c08100c0425,0x303c08100c0425,0x8c08100c0425,0x2c3008100c0425,0x3c68100c0425,0x2c68100c0425,0x3c5c100c0425,0x2c5c100c0425,0x303c100c0425,0x8c100c0425]
set_option maxHeartbeats 0 in
theorem cap_l_7_25 : LevelM cap_T cap_d_7_25 := capStep cap_l_6 (decHints cap_H 84 [0xe40040671df0e4,0x21ef0e45a1df0e4,0x1df040f53df5af4e,0xc1a1df481df1006b,0xdfae04b1df821dfb,0xaf0e40e02a1df581,0xbb1df4971df1e43a,0x1df8818116686384,0x62daa312d88cd8a7,0x1df00bc1e0116daf,0xce09b1df82]) (by decide +kernel)
def cap_d_7_26 : List EntM := decD cap_WS 256 7 [0x2c30100c0425,0x814c00c0425,0x815180c0425,0x300814bc0c0425,0x818201c04386d,0x818e0201c046d,0x8c180c201c046d,0x3c58180c1c046d,0x3c180c1c046d,0x814100c1c046d,0x858100c20046d,0x814100c20046d,0x8100c20046d,0x81458100c046d,0x814100c046d]
set_option maxHeartbeats 0 in
theorem cap_l_7_26 : LevelM cap_T cap_d_7_26 := capStep cap_l_6 (decHints cap_H 101 [0xf77fbb1dfcb1dfcd,0xdf781dfc71dfcd85,0x5f0ba1df6a1df3a1,0x351df47fb0f2e409,0xc9f40881df55f44,0x91df4b0fa81df1e4,0xdf451df4147a1dfe,0xacb1df40f91dfc81,0xf2c1df4c1dfeb1df,0xc1dfdc1df13d6c1d,0x33deb1df113ec3d2,0x21ef3d13d3d1df3d,0xdf9d3c1df1c1dff0,0x1df6c1df4c1dfdc1,0xdf37c1df5c1dffc,0xf021ef345dfa31a6,0x1dfac1df63d1df13,0x1df3a60dfec1df0d,0xc1df0c1dffb1df92,0x21ef345dfbc1df8,0x5d1df2d1df1d1dff]) (by decide +kernel)
def cap_d_7_27 : List EntM := decD cap_WS 256 7 [0x300814100c046d,0x814100c04656d,0x8182820056d,0x814100c056d,0x814100c0609,0x814100c060d,0x81440100496,0x3c0814100496,0x2c0814100496,0x3008140496,0x8401004608a,0x8141048048a,0x8401020048a,0x8144010048a,0x1821a01c0439]
set_option maxHeartbeats 0 in
theorem cap_l_7_27 : LevelM cap_T cap_d_7_27 := capStep cap_l_6 (decHints cap_H 66 [0xf4d1dfcc1df9c1df,0xef76be53df1f021e,0xb1b07d1df0600121,0x1b1007d1df1b0e01,0xa0441b41b441b443,0xf2bf0059fc21dfa0,0xaf2bf1e002fd21d,0xa31df4e5adf4d1fa,0x25522dd21af44]) (by decide +kernel)
def cap_d_7_28 : List EntM := decD cap_WS 256 7 [0x50f4201c0439,0x3c58181c043a,0x814f41c0439,0x81410d0043a,0x2c084010043a,0x814dc10043a,0x3c08b010043a,0x8145810043a,0x8b41410043a,0x2c301410043a,0x815241c0505,0x2c30140c049a,0x84010280462,0x300814280462,0x84010340462]
set_option maxHeartbeats 0 in
theorem cap_l_7_28 : LevelM cap_T cap_d_7_28 := capStep cap_l_6 (decHints cap_H 50 [0x252269feb1dfa1e5,0x2b091f02b2b2582,0xf2b3affb1dfdd1df,0x5f25f77f0dd1df2b,0xf85f2bf2822526ce,0xdf0e5adf0a3fad0d,0xf47cf6afbf2dfee1,58797]) (by decide +kernel)
def cap_d_7_29 : List EntM := decD cap_WS 256 7 [0x8dc100c0462,0x858100c0462,0x300814280466,0x840100c054a,0x14180d28481c05,0x180c21281c05,0x50180c21281c05,0x14180d281c05,0x814180d281c05,0x14180da01c05,0x180c22781c05,0x50180c22781c05,0x50f470201c05,0x138180c201c05,0x81458281c06]
set_option maxHeartbeats 0 in
theorem cap_l_7_29 : LevelM cap_T cap_d_7_29 := capStep cap_l_6 (decHints cap_H 46 [0x1df3e5adfbcadf2b,0xe5df0c1dfe5adf9f,0x58221523e1dfc2f8,0xf5325e1df214e1df,0x2d0f955155216e1d,0x2df1b1291f5c8adf,0xd7f1c1df1e1df0cf]) (by decide +kernel)
def cap_d_7_30 : List EntM := decD cap_WS 256 7 [0x2c3014281c06,0x3c5818e01c06,0x814f4341c05,0x814f4701c05,0x153840180c1c05,0x1538180c1c05,0x81538180c1c05,0x15f0180c1c05,0x6814f40c1c05,0x2c58100c1c06,0x8110d844806,0x81410844806,0x2c1410284806,0x81410704806,0x2c107c0c4806]
set_option maxHeartbeats 0 in
theorem cap_l_7_30 : LevelM cap_T cap_d_7_30 := capStep cap_l_6 (decHints cap_H 49 [0x3f8cfd51df01e1df,0x901df2c1dffe1df3,0xf2822d0f8f5adf2,0x26f1df5825f1df2d,0x12121273f51249f1,0xf423f3c1df1e1df1,0xf08fde1dff7f7e1d,0xa2f3dc7f22]) (by decide +kernel)
def cap_d_7_31 : List EntM := decD cap_WS 256 7 [0x8c14100c4806,0x10180c21a005,0x8141034a406,0x8141034cc06,0x8c14100ccc06,0x2c14100ccc06,0x300814842006,0x2c3014282006,0x85810e02006,0x85810342006,0x8c58100c2006,0x2c58100c2006,0x81410292006,0x8141028d006,0x8141034d006]
set_option maxHeartbeats 0 in
theorem cap_l_7_31 : LevelM cap_T cap_d_7_31 := capStep cap_l_6 (decHints cap_H 37 [0xe1df5315f8f161df,0x61df361df07af066,0xe1df12f561df15f4,0xb3f35fbaf04f9af8,0x1df0b4c1dffe1df0,0xf6c1df3d05c1df1f,0xb861df16f7c1df86,0x961df1]) (by decide +kernel)
def cap_d_7_32 : List EntM := decD cap_WS 256 7 [0x81410350006,0x81440108406,0x3c0814108406,0x2c0814108406,0x3008148406,0x2c0814115406,0x814127c2806,0x3c1440102806,0x2c1440102806,0x2c0840102806,0x814dc102806,0x81654102806,0x3c08b0102806,0x81458102806,0x91414102806]
set_option maxHeartbeats 0 in
theorem cap_l_7_32 : LevelM cap_T cap_d_7_32 := capStep cap_l_6 (decHints cap_H 44 [0xfb61df7e1dfa61df,0x3bf17fd61df08e1d,0x74f3bf00c3fe61df,0xafae1dfb6fd2fa5f,0x1df271df61bc4ff,0x1b26f371dfde1dfb,0x1b0471df01b091f0,0x8c1dfbe1df0cf2df,0xb9f671df0571df]) (by decide +kernel)
def cap_d_7_33 : List EntM := decD cap_WS 256 7 [0xb1814102806,0x8b414102806,0x1500814102806,0xd80814102806,0x2c5c14102806,0x2d5c14102806,0x2c3014102806,0x815302806,0x8b814402806,0x300814402806,0x300814582806,0x8b8142806,0x303c08142806,0x2c3008142806,0x303c142806]
set_option maxHeartbeats 0 in
theorem cap_l_7_33 : LevelM cap_T cap_d_7_33 := capStep cap_l_6 (decHints cap_H 64 [0xf0ee1df0bcf61b1b,0xa71df091fcdacf5a,0xb71df0cd48adf58f,0x2fc71df0be1df46f,0xf7d1df1b1b0088fe,0xe1df0032fdcff71d,0x81df9c1dfcf2dfc,0x1bde1df7e1dfa03f,0xd3f481dfccf1be7f,0xa0cf14f581df0f2f,0xfdafcaf66cd8e1df,0xa6f645f07]) (by decide +kernel)
def cap_d_7_34 : List EntM := decD cap_WS 256 7 [0x2c30142806,0x8145810e006,0x87840103406,0x2c0840103406,0x814dc103406,0x81458103406,0x8b414103406,0x94414103406,0x8b814103406,0x303c14103406,0x2c3014103406,0x81440128006,0x8144010a806,0x8b41410a806,0x81440108006]
set_option maxHeartbeats 0 in
theorem cap_l_7_34 : LevelM cap_T cap_d_7_34 := capStep cap_l_6 (decHints cap_H 41 [0xce1dfae1df3bf2bf,0xf09f6cf781dfb5f0,0xac1df0f1df0ebf98,0x391df91f0091df,0xf491dfbc1df2f1df,0xf07e1df691df591d,0xdf8e1dfa11df791d,0xf34f79fb91df01f1,0xc6fc91df02f1df3b,2863]) (by decide +kernel)
def cap_d_7_35 : List EntM := decD cap_WS 256 7 [0x81458108006,0x3c0814108006,0x2c0814108006,0x2c3014108006,0x81440107006,0x2c0840107006,0x2c3014107006,0x2c40107c0c06,0x8b8147c0c06,0x303c147c0c06,0x2c30147c0c06,0x2c3015600c06,0x8165c100c06,0x8c1440100c06,0xd80840100c06]
set_option maxHeartbeats 0 in
theorem cap_l_7_35 : LevelM cap_T cap_d_7_35 := capStep cap_l_6 (decHints cap_H 46 [0xa1dfcc1df3f1df00,0xf2a1df044f1a1df0,0xf3a1df03f1dfcdfb,0xfae1df4a1dfe4f19,0xf4f0df6a1df04f1d,0xa1df7e1dfa8f3d53,0x9a1df8e1dfb11df8,0xf39f18f3bf29f54f,0xf0dfba1dfae1dfd4,0xdf0bf8d1df0056f9,458401]) (by decide +kernel)
def cap_d_7_36 : List EntM := decD cap_WS 256 7 [0x81660100c06,0x3c1458100c06,0x8c1458100c06,0x2c1458100c06,0x2c0858100c06,0x3c58100c06,0x2c3058100c06,0x2c58100c06,0x2cb814100c06,0x2d6414100c06,0x30d814100c06,0x2cec14100c06,0x8c3c14100c06,0x2c8c14100c06]
set_option maxHeartbeats 0 in
theorem cap_l_7_36 : LevelM cap_T cap_d_7_36 := capStep cap_l_6 (decHints cap_H 72 [0xd1f1df1bf6d1df00,0xf3d099feaffc1df3,0xf1dfdbf1b1df0d1d,0xcc0df2b1df1d1df2,0xdfe1df6a68f2d1df,0xff6f13d1dfdc1df3,0xbf4d1df3f1dfce1d,0xdfbe1dfdd1dfe3fc,0x1dfec1df4f1df0f1,0xf3dde1dfc8f66f5d,0xdbadf1cfa9f3b1d,0xf53dfee1df2cf4af,0x611df6b1df09f1df,0xfd8f7b1df91f078f,0x76f89f8b1df3391,0x63fe6f95f3d]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_7 : List EntM := (((((cap_d_7_0 ++ cap_d_7_1) ++ (cap_d_7_2 ++ cap_d_7_3)) ++ ((cap_d_7_4 ++ cap_d_7_5) ++ (cap_d_7_6 ++ (cap_d_7_7 ++ cap_d_7_8)))) ++ (((cap_d_7_9 ++ cap_d_7_10) ++ (cap_d_7_11 ++ cap_d_7_12)) ++ ((cap_d_7_13 ++ cap_d_7_14) ++ (cap_d_7_15 ++ (cap_d_7_16 ++ cap_d_7_17))))) ++ ((((cap_d_7_18 ++ cap_d_7_19) ++ (cap_d_7_20 ++ cap_d_7_21)) ++ ((cap_d_7_22 ++ cap_d_7_23) ++ (cap_d_7_24 ++ (cap_d_7_25 ++ cap_d_7_26)))) ++ (((cap_d_7_27 ++ cap_d_7_28) ++ (cap_d_7_29 ++ (cap_d_7_30 ++ cap_d_7_31))) ++ ((cap_d_7_32 ++ cap_d_7_33) ++ (cap_d_7_34 ++ (cap_d_7_35 ++ cap_d_7_36))))))
set_option maxRecDepth 16384 in
theorem cap_l_7 : LevelM cap_T cap_d_7 := (LevelM_append (LevelM_append (LevelM_append (LevelM_append (LevelM_append cap_l_7_0 cap_l_7_1) (LevelM_append cap_l_7_2 cap_l_7_3)) (LevelM_append (LevelM_append cap_l_7_4 cap_l_7_5) (LevelM_append cap_l_7_6 (LevelM_append cap_l_7_7 cap_l_7_8)))) (LevelM_append (LevelM_append (LevelM_append cap_l_7_9 cap_l_7_10) (LevelM_append cap_l_7_11 cap_l_7_12)) (LevelM_append (LevelM_append cap_l_7_13 cap_l_7_14) (LevelM_append cap_l_7_15 (LevelM_append cap_l_7_16 cap_l_7_17))))) (LevelM_append (LevelM_append (LevelM_append (LevelM_append cap_l_7_18 cap_l_7_19) (LevelM_append cap_l_7_20 cap_l_7_21)) (LevelM_append (LevelM_append cap_l_7_22 cap_l_7_23) (LevelM_append cap_l_7_24 (LevelM_append cap_l_7_25 cap_l_7_26)))) (LevelM_append (LevelM_append (LevelM_append cap_l_7_27 cap_l_7_28) (LevelM_append cap_l_7_29 (LevelM_append cap_l_7_30 cap_l_7_31))) (LevelM_append (LevelM_append cap_l_7_32 cap_l_7_33) (LevelM_append cap_l_7_34 (LevelM_append cap_l_7_35 cap_l_7_36))))))
def cap_d_8_0 : List EntM := decD cap_WS 256 8 [0x8180c201c05a5,0x50180c201c05a5,0x814180c1c05a5,0x810180c2005a5,0x818201c04384d,0x5018201c04384d,0x814181c04384d,0x814180c1c04644d,0x180c20481c044d,0x50180c20481c044d,0x14180c481c044d,0x814180c481c044d,0x180c20d41c044d,0x50180c20d41c044d,0x81834201c044d]
set_option maxHeartbeats 0 in
theorem cap_l_8_0 : LevelM cap_T cap_d_8_0 := capStep cap_l_7 (decHints cap_H 125 [0x11e92712742f11e7,0xf51b221e1221e51e,0xf54577110e752202,0x22852e250e257102,0x255db3e5152df2e5,0xe5f583e2352df50e,0x12562df12f5f1258,0x2df21662df255112,0xf58820e12762df46,0x15c3f1862df25116,0x2df0e511515a62df,0xbdf242fd0f0e21b6,0x50e2852c3]) (by decide +kernel)
def cap_d_8_1 : List EntM := decD cap_WS 256 8 [0x81870201c044d,0x501870201c044d,0x40180c201c044d,0x68180c201c044d,0x5c180c201c044d,0x31c180c201c044d,0x30180c201c044d,0x50f40c201c044d,0x81418341c044d,0x81418701c044d,0x1440180c1c044d,0x81440180c1c044d,0x680814180c1c044d,0x5c0814180c1c044d,0x6814180c1c044d]
set_option maxHeartbeats 0 in
theorem cap_l_8_1 : LevelM cap_T cap_d_8_1 := capStep cap_l_7 (decHints cap_H 156 [0x922952242fd0f0e2,0x12559559c62df51e,0xf596bdf12d62df12,0xd21ef225112176bd,0xf99112952703df19,0x1800f118191ee21e,0xf9915155191933f1,0xfe0fdbdb11bd21e,0x159923f9100f00fe,0xef514a0dfb4f990e,0xe2172df5229bd21,0x50e25888f58c3bdf,0x5280cf580e2272df,0x472df372df20e122,0x572df15218b2f582,0xf522153f1e4f1fbf,0x2528d4f5822772d]) (by decide +kernel)
def cap_d_8_2 : List EntM := decD cap_WS 256 8 [0x5c14180c1c044d,0x814f40c1c044d,0x814100c1c044d,0x814100c20044d,0x814100c044d,0x2c0814100c044d,0x50180c201c049045,0x818201c043845,0x5018201c043845,0x8101820043845,0x8180c20049845,0x810180c20046445,0x50180c20481c0445,0x50180c20d41c0445,0x50180c20cc1c0445]
set_option maxHeartbeats 0 in
theorem cap_l_8_2 : LevelM cap_T cap_d_8_2 := capStep cap_l_7 (decHints cap_H 171 [0x8856f00f2e80e188,0x4f221122a2f1800f,0x12772df121590dfb,0xcd88488188411221,0xf8822f56f53f8848,0xf44b3f4b0f4e4812,0x48f26f4c4f416fc3,0x401fcd0e476bdf14,0xe5f01fd4fe4f4b8f,0x8f01f4f5f0e4a3f4,0xfcd01f488fb0fcd5,0xffbfc8fa8f98f4eb,0xcf4b0f446f4e4b2,0xf90442c0dfcc0df4,0x1edb0a8e01ea8d3d,0xe068f0e01eadb8e0,0x10aa7a00a0e3f0a2,0xa0084f001068f00,0x90e0d8f63f10a66f,9]) (by decide +kernel)
def cap_d_8_3 : List EntM := decD cap_WS 256 8 [0x50180f20201c0445,0x81828201c0445,0x81880201c0445,0x501880201c0445,0x3c180c201c0445,0x2c180c201c0445,0x51f40c201c0445,0x814100c1c0445,0x8180c22840445,0x50180c22840445,0x8180c20f00445,0x8101828200445,0x81828200445,0x30081828200445,0x8101880200445]
set_option maxHeartbeats 0 in
theorem cap_l_8_3 : LevelM cap_T cap_d_8_3 := capStep cap_l_7 (decHints cap_H 208 [0xdf70760701e71909,0x4f06707229df070b,0x3e909706001e706f,0x1611a1911e9092e0,0xfe0fdbdb111e900f,0x21ef0e900f900fe0,0xa0dfbc91fe21effe,0x1b01e1b92e1db1b,0xf4f1b01b01b01b0e,0xdffe21ef774cf100,0xf1e98c1701aa79e2,0xdbdb9fe21effe21e,0x616698c98c09a0df,0xf21ef116d01101,0x67001e7014411ef,0x31f670770067604f,0xf006003cf8cbd0df,0xbf631f60d8f0e068,0x1ff3f635f4bf25f4,0xe74bf4bf013f0e0d,0x78c766b6f8c67aa0,0x13f706632f06001e,0]) (by decide +kernel)
def cap_d_8_4 : List EntM := decD cap_WS 256 8 [0x8e4180c200445,0x3008e4180c200445,0x3c0810180c200445,0x3c10180c200445,0x9d0180c200445,0x811f40c200445,0x814100c200445,0x814100c0445,0x300814100c0445,0x8180c201c0689,0x50180c201c0689,0x818201c043981,0x50180c201c0581,0x814180c1c0581,0x810180c200581]
set_option maxHeartbeats 0 in
theorem cap_l_8_4 : LevelM cap_T cap_d_8_4 := capStep cap_l_7 (decHints cap_H 216 [0xf1f2f011005cf1bc,0x14f004c6df14c6d,0x116614c6dff3fe8f,0x1f62d134f00f6aa6,0xc11cf7aa0e7100fd,0x18cad0df70119cf8,0x21ef77c80dfbc0e7,0x31f0e1aaad21efad,0x6611661b11773cf7,0x1ef60f21efbc6aa0,0x71f34fe8f661b441,0xcf16dc2f67cf25f6,0x9cf1b71fbc1b01b8,0x66f00e3f0e009f1b,0x4f71f0063f02cf1b,0xbc0bcd2f01b35f0,0xdfa6f1bf2f01b03f,0xf1b0ea0e1bd6fee0,0x32f1b0e2fb6f1b71,0x1b6cfc6f14f24f1b,0x9c24df12150f2112,0xe2150f950f50e19,0x2e15253e242f542f,0x78f51b232e155153,0x378f545371177521,87]) (by decide +kernel)
def cap_d_8_5 : List EntM := decD cap_WS 256 8 [0x818201c38568d,0x81822101c043855,0x1820481c043855,0x9e018201c043855,0x81018201c043855,0x1a818201c043855,0x5c18201c043855,0x5018201c043855,0x814181c043855,0x8101820043855,0x8180c201c049855,0x810180c20049855,0x14180c481c0455,0x180ca41c0455,0x8101828201c0455]
set_option maxHeartbeats 0 in
theorem cap_l_8_5 : LevelM cap_T cap_d_8_5 := capStep cap_l_7 (decHints cap_H 142 [0xd86fdd25205f82dd,0x2e16df522852522d,0x55881e25052dfa0e,0x8a270f36f2c26df2,0xf8852285a0e2522a,0x5af8fa88a5e8050d,0x5a51ea1f5152df0e,0x5f583e2352df5225,0x41e70f96f0e52581,0xdf936f70fa5515f5,0x6fd14dfa96fad14,0xf53320e1962df31a,0x1e32e11e31125376,0x3e6f3e383d8f8fec,0x6dbf6ec3d38f1e]) (by decide +kernel)
def cap_d_8_6 : List EntM := decD cap_WS 256 8 [0x81828201c0455,0x81834201c0455,0x81870201c0455,0xb0180c201c0455,0x264180c201c0455,0x30180c201c0455,0x81418341c0455,0x1440180c1c0455,0x1a814180c1c0455,0x5c14180c1c0455,0x814100c1c0455,0x8180c22680455,0x10180c20480455,0x8101828200455,0x3c08101828200455]
set_option maxHeartbeats 0 in
theorem cap_l_8_6 : LevelM cap_T cap_d_8_6 := capStep cap_l_7 (decHints cap_H 184 [0x70df870df36f660f,0x2d664f901df60f68,0xdf242fd0f42f264f,0xf42f250e2852c3b,0x553e1922952242fd,0x5350f21ef345f533,0xf411ef33adf30e15,0xa13119321586f8d2,0x72df52931300f611,0x5854f58c3bdf0e21,0x199f512672df2e12,0x2323acf5321e1521,0x611df00f118131e1,0x184131140e100f81,0xdbf611df0e14180f,0xadf0e12139df1618,0xadf05f8d2139df33,0x51f72df3191295c2,0x64f6376f53645f53,0x2d679f64fd3f96f6,0xf44fb01df69f664f,23]) (by decide +kernel)
def cap_d_8_7 : List EntM := decD cap_WS 256 8 [0x300810180c200455,0x1a810180c200455,0x5c10180c200455,0x303c10180c200455,0x3010180c200455,0x814100c200455,0x814100c0455,0x3c0814100c0455,0x180c201c05ad,0x10180c2005ad,0x810180c2005ad,0xec10180c2005ad,0x8180c201c0559,0x814180c1c0559,0x8180c201c05f9]
set_option maxHeartbeats 0 in
theorem cap_l_8_7 : LevelM cap_T cap_d_8_7 := capStep cap_l_7 (decHints cap_H 201 [0xf5351307f69f189f,0xf1aa3110e363ac,0xf65bfe6f133611df,0xbcf6161f21ef901d,0xf6aa3100f1117f1,0x1df62d59f631dcf0,0x6f1341410e4346b0,0x441411e4614d3f47,0xe406f415f80facf1,0xf80f80f79f80f410,0xf89f14f6f80f1454,0xf41444f2e499f1dc,0xe31e11e3111e41bc,0x310e01e303e32e01,0x30364e031010101,0x131010361e063ccf,0x101310106101010,0x12922950f2126101,0x250f28a11df50f82,593417]) (by decide +kernel)
def cap_d_8_8 : List EntM := decD cap_WS 256 8 [0x810180c2005f9,0x50180c201c0569,0x814180c1c0569,0x810180c200569,0x818201c043875,0x814181c043875,0x8101820043875,0x814180c1c046475,0x810180c20046475,0x814180c481c0475,0x81828201c0475,0x81834201c0475,0x818a8201c0475,0x1d408180c201c0475,0x81418341c0475]
set_option maxHeartbeats 0 in
theorem cap_l_8_8 : LevelM cap_T cap_d_8_8 := capStep cap_l_7 (decHints cap_H 99 [0xf0e100b11df0a0aa,0x50f121350f150fa1,0xf470f1150f21b9f,0xc2e2650fa9f3b9f5,0x37f007e2029c21e9,0x7f041e9c05505502,0xebbdf57febbdf003,0xe760dd3df1e7657f,0x22022ebbdf1e2000,0xbbdf2e2027221e70,0x2121df00e]) (by decide +kernel)
def cap_d_8_9 : List EntM := decD cap_WS 256 8 [0x81418a81c0475,0x81440180c1c0475,0x8b414180c1c0475,0x1d40814180c1c0475,0x816900c1c0475,0x8180c21080475,0x814180d080475,0x8180c20f00475,0x8101828200475,0x81018a8200475,0x8b410180c200475,0x1d40810180c200475,0x8bc180c200475,0x812900c200475,0x814100c200475]
set_option maxHeartbeats 0 in
theorem cap_l_8_9 : LevelM cap_T cap_d_8_9 := capStep cap_l_7 (decHints cap_H 129 [0x22221df01b0e2eb2,0xef22521dfe9fd9f0,0x1ecbc22f21ef2f21,0x3f21efeb2365f332,0x3329e2df2f21ef37,0x2f21ef2f21ef2252,0x52265f51b23f21ef,0xf31c030a14df30e6,0x1e7004f21ef1e5d,0x2e70627f06dd3df,0x1dfe9f076221df04,0x5f5335373f21ef52,0x21ef5f21ef775336,0x773033573ecbc75f,0x1efebeb0e433eb43,0x1c464646eb64f2]) (by decide +kernel)
def cap_d_8_10 : List EntM := decD cap_WS 256 8 [0x87814100c0475,0x814100c0475,0x8b0180c201c04fd,0x8180c201c04fd,0x810180c2004fd,0x810180c20066d,0x814180c1c046579,0x8180c201c0579,0x814180c1c0579,0x818201c3824ad,0x814181c3824ad,0x8180c1c6024ad,0x818341c0424ad,0x8100c200424ad,0x814100c0424ad]
set_option maxHeartbeats 0 in
theorem cap_l_8_10 : LevelM cap_T cap_d_8_10 := capStep cap_l_7 (decHints cap_H 237 [0xbeb41b1b441b1beb,0x1b1be9f4eb221df1,0xdf1b0465f1b0eeb4,0xf441b0eb37feb521,0x21dfebeb27feb457,0xd9f1b0eb1c00eeb1,0x3733a33778c8c364,0x1df8c6aa3378c38c,0x18c721df731f6392,0xf0ed21efa21df040,0x2c3bdfc21df6f21e,0x52c3bdf521e21ef1,0xd21df581e21ef212,0xdbd25c3bdf2c3bdf,0xdff7f522161df82b,0xe2731df6c2d51,0xbdbd250e2f21df58,0x208f8bc7f527af82,0x80af200e2831df6c,0x1df824b250031df5,0x71df6b284f84f2c7,0x6b80af00e2a71dfb,0x3a1df0226b331df,0xf00e28af2b91df02,0xb0b0e40631df000a,0x4ec1df43d1df6430,0xf21dfb0f42e21ef4,0xb0b44431df4131df,0x42b432dfa02df440,0x31dfb0f2e4a12df,0x31df331df44231df,0x40631df405]) (by decide +kernel)
def cap_d_8_11 : List EntM := decD cap_WS 256 8 [0x818341c0424a1,0x8100c200424a1,0x814100c0424a1,0x68180c201c04a1,0x680814180c1c04a1,0x6814180c1c04a1,0x814180c1c057025,0x818341c049025,0x6808180c1c049025,0x8100c20049025,0x814100c049025,0x8181c04608825,0x818201c048825,0x814181c048825,0x8181c048825]
set_option maxHeartbeats 0 in
theorem cap_l_8_11 : LevelM cap_T cap_d_8_11 := capStep cap_l_7 (decHints cap_H 228 [0xf8d24a1df82200e2,0xd0f82c91df52c90d,0xaf582f31df4e21ef,0xb443c44ab2b44582,0xef1444d1df6430b0,0x31df931df0e42211,0xf440b0b44ab2b44a,0x1443c44532dfd02d,0x1af44141df041df4,0x31dfd31df2af4b0f,0xef52a11ef22e144e,0x41df12703df12211,0x141df584e2f31df0,0x202020226b75f128,0xf411ef21b9df26b,0x3430b344b42077f0,0xef4529df37f21ef4,0xb044647f21eff411,0xf5411ef0e475f400,0x1f200e24077f403a,0xd841df5d01e26b25,0xd0202202e25d1e25,0x25d247f251f287f5,0x5f5d20a7f5d0205e,0x1df25d0220af2028,0x1f020e05d51f00b4,0xf5d05d51f0205d25,0x5d5d51f0097]) (by decide +kernel)
def cap_d_8_12 : List EntM := decD cap_WS 256 8 [0x81820481c043825,0x81418481c043825,0x84018201c043825,0x680818201c043825,0x5c0818201c043825,0x924201c043825,0x810201c043825,0x81440181c043825,0x680814181c043825,0x5c0814181c043825,0x3c08181c043825,0x2c08181c043825,0x815241c043825,0x814101c043825,0x8141020043825]
set_option maxHeartbeats 0 in
theorem cap_l_8_12 : LevelM cap_T cap_d_8_12 := capStep cap_l_7 (decHints cap_H 141 [0xb2351df8b47f2a8b,0xaff41df0e2451df8,0xef22151df8a08b26,0x8848822825225f21,0xa0402eab2bab0e0,0x1df22751df8b85f8,0x5f8b0267f051dfb4,0x82e201e2251df805,0x2e20203e2508b7f5,0xb52df6c2508d7f58,0x8848828b82251e2,0x55f0403eab2bab3e,0x7f40fcf400e480e0,0x4ab42b44ab42b448,0x4451df404351df40]) (by decide +kernel)
def cap_d_8_13 : List EntM := decD cap_WS 256 8 [0x81020043825,0x81410043825,0x818201c050425,0x814181c050425,0x814100c20049825,0x8100c20049825,0x814100c049825,0x814180c1c05d825,0x8180c481c046025,0x818341c046025,0x840180c1c046025,0x6808180c1c046025,0x5c08180c1c046025,0x8100c1c046025,0x8100c20046025]
set_option maxHeartbeats 0 in
theorem cap_l_8_13 : LevelM cap_T cap_d_8_13 := capStep cap_l_7 (decHints cap_H 257 [0x2bf21df4361df6c4,0xc00ecf0406af4a44,0x2babab2babab2b46,0xdf6c4a0b7f4a40ab,0x51df42b031df4461,0x7f0e0741df067f46,0xb4ab2bab6c0497fa,0xf0400ab2babab2ba,0xf22d7f4751dfa51d,0x2e20bd26c528731d,0xdf2250e2361df580,0xbd26cb52df528831,0x50461df582e25d20,0xbd14dfab40fcf402,0xf0043bc131dfa30a,0x1ef84fababa10bec,0x561dfabd14df68f2,0xbc231dfe61df4a0,0x2df040e00b741df0,0xfab8f21ef84fabb1,0xafbaf2e00eabd14d,0x5f8b247f8b6b74f9,0x26b2025d02200e2a,0x28b85f0471df003e,0xf6b2b41df671df8b,0x8848aaf8b18015a,0x84f0eab2bab81e04,0x4b42b0aaf0e0abab,0x400b87f04bb44344,0x404484f4ab42b441,0xfaf4a5f40]) (by decide +kernel)
def cap_d_8_14 : List EntM := decD cap_WS 256 8 [0x814100c046025,0x8100c046025,0x81834201c046425,0x81418341c046425,0x818341c046425,0x914180c1c046425,0x2c08180c1c046425,0x814100c1c046425,0x814100c20046425,0x8100c20046425,0x814100c046425,0x8180c201c054025,0x814180c1c054025,0x814180c1c057425,0x8180c1c058825]
set_option maxHeartbeats 0 in
theorem cap_l_8_14 : LevelM cap_T cap_d_8_14 := capStep cap_l_7 (decHints cap_H 151 [0x74f400ba7f00e42b,0x71df4ab42b484f44,0x671df404471df402,0xdf6c42b331df42b4,0xdf05af4571df4580,0xdf46b400497f0841,0x2bab84f2babab822,0x371df0ab2babab,0xe71df26b971df06c,0xe0981df2081df26b,0x6dfe7f005e21ef4,0x8a1df00b5f0caf03,0xf4e71df41475f108,0xd1df413550dfa81d,0xf15e21efab610b15,0xfb81df4306dfd71d,0x74ff02df00b0550d,0x1efabab422df4caf,0x7f081df0f71df5e2,0xff41dfb5f0306dfe,0x581df6b051df481d,0xb9df121320daf16b,0x6b6b9f21ef21]) (by decide +kernel)
def cap_d_8_15 : List EntM := decD cap_WS 256 8 [0x8180c1c054825,0x8180c201d7c0425,0x814180c1d7c0425,0x81835081c0425,0x814180d4c1c0425,0x8183420481c0425,0x8141834481c0425,0x81834481c0425,0x2c08180c481c0425,0x3c180c481c0425,0x2c180c481c0425,0x814100c481c0425,0x814180ca41c0425,0x8180ca41c0425,0x8141028201c0425]
set_option maxHeartbeats 0 in
theorem cap_l_8_15 : LevelM cap_T cap_d_8_15 := capStep cap_l_7 (decHints cap_H 108 [0xb82284f1e2002322,0x1dfa81df6b881df6,0x283f21ef981dfb8,0xb06a1df7a1df1e02,0x18a1df0a91df8000,0x2180df2f9f218f01,0x81df091df047f26b,0x8dc0f0bd00bfc0fc,0x32322d81df1bfc0f,0xf588210e215eaf53,0x81df7d1df0251b1d,0xc8e81df02b1df83c,0x139d39d3151df31e,0x7e3df608d1df09d0,0]) (by decide +kernel)
def cap_d_8_16 : List EntM := decD cap_WS 256 8 [0x81028201c0425,0x8401834201c0425,0x68081834201c0425,0x5c081834201c0425,0x92434201c0425,0x81034201c0425,0x818a8201c0425,0x81870201c0425,0xe808180c201c0425,0x19c08180c201c0425,0x93c0c201c0425,0x9fc0c201c0425,0x6808100c201c0425,0x8180d201c0425,0x814180cd01c0425]
set_option maxHeartbeats 0 in
theorem cap_l_8_16 : LevelM cap_T cap_d_8_16 := capStep cap_l_7 (decHints cap_H 148 [0x66c24df0606ec60,0xf1c1df6191df6606,0x2c0f22c1df0e2c0,0x21ef2e81df83c1df,0xef2be2df5f21efaf,0xe2e1f0e242fbf21,0xbf44e040e1f0b084,0xe1f003c1df0e02,0xf0600e20b08c81df,0x1e20b200e205c1d,0x1df202208c1df002,0xc1dfd51df8b202d8,0x6f7f8d232238612e,0x51121232233d1df5,0x11ef51123114d1df,0xd1df51321128632a,0x81df26d1df512115,47]) (by decide +kernel)
def cap_d_8_17 : List EntM := decD cap_WS 256 8 [0x814180d001c0425,0x818349c1c0425,0x81410281c0425,0x8144018341c0425,0x84018341c0425,0x68081418341c0425,0x5c081418341c0425,0x87818341c0425,0x680818341c0425,0x5c0818341c0425,0x3c0818341c0425,0x1b40818341c0425,0x2c0818341c0425,0x81524341c0425,0x81410341c0425]
set_option maxHeartbeats 0 in
theorem cap_l_8_17 : LevelM cap_T cap_d_8_17 := capStep cap_l_7 (decHints cap_H 166 [0x4e28091df337d1df,0x2f81df202202bf00,0x91df591df5a1df00,0xe1df1e0824df0e03,0xf491df3e03e1df01,0x2180df20f1df291d,0xf1dfc0fc9f26b85f,0xc0f08dbd0891df01,0x1dfc0f22f1df2c0f,0xdf004e2691df803f,0x4e21ef2791df05f1,0x1df26bb41dff31df,0x1df06f1df180dfe9,0xdf0180df0b08da9,0xe0a91df286a1df18,0x585e23e049f0e020,0xd01f22052020873f,0x11ef20306df00b28,0xbedf0e09f1df0084,0x5dfae21ef9e21efe,0x8bf1df584e20e0bf,0xbf21efbf21ef2520,0x4080b842020280e2,0x3f1df05f1df46e0,0x8c9f2e]) (by decide +kernel)
def cap_d_8_18 : List EntM := decD cap_WS 256 8 [0x810341c0425,0x81418a81c0425,0x81418701c0425,0x818701c0425,0x2c0818701c0425,0x2c0840180c1c0425,0x3c40180c1c0425,0x2c40180c1c0425,0x814dc180c1c0425,0x8dc180c1c0425,0x8b414180c1c0425,0x94414180c1c0425,0xe80814180c1c0425,0x19c0814180c1c0425,0x914180c1c0425]
set_option maxHeartbeats 0 in
theorem cap_l_8_18 : LevelM cap_T cap_d_8_18 := capStep cap_l_7 (decHints cap_H 143 [0x1df8000b7a1df2e0,0x20b4e049f00fe0e9,0x20b2002006bf000e,0x202020ff1df001e,0x1df200201e2f91df,0xdf3e02020200200a,0x102df584e26e0002,0x12f91df012df5208,0x2122151112df5122,0x312df528212df582,0x1df1680df80691df,0xdf0119d9d139d125,0x1812df22791df712,0x1df08f8b281891df,0x12df828afa12dfa7,0xdf58221218a91dfc,0x250203422]) (by decide +kernel)
def cap_d_8_19 : List EntM := decD cap_WS 256 8 [0x3c6808180c1c0425,0x2c6808180c1c0425,0x15008180c1c0425,0xd808180c1c0425,0x2c5c08180c1c0425,0x3c68180c1c0425,0x2c68180c1c0425,0x3c5c180c1c0425,0x2c5c180c1c0425,0x8153c0c1c0425,0x815fc0c1c0425,0x680815240c1c0425,0x2c09240c1c0425,0x814bc100c1c0425,0x81440100c1c0425]
set_option maxHeartbeats 0 in
theorem cap_l_8_19 : LevelM cap_T cap_d_8_19 := capStep cap_l_7 (decHints cap_H 144 [0xa1df722df2622df1,0x3150f1be21ef0e20,0x21ef1e250f1c34df,0xdf38822df50f82be,0x1922df250f020c34,0x138d22df58211210,0x2528e22df581e212,0xf22df00f11818388,0xf2e81880118100f1,0x208100f88032df00,0xb71df22c7f8d2232,0x4bb91df20432df58,0xd81532df580e2322,0x1ef22524bc91df28,0xf212112121221bf2,0xdf00300391df961d,0x81c9f812]) (by decide +kernel)
def cap_d_8_20 : List EntM := decD cap_WS 256 8 [0x680814100c1c0425,0x300814100c1c0425,0x3c08100c1c0425,0x2c08100c1c0425,0x814bc0c1c0425,0x8180c212c0425,0x814180d2c0425,0x8180c22000425,0x814180e000425,0x5c08180c21080425,0x8100c21080425,0x5c0814180d080425,0x814100d080425,0x814100c20f00425,0x8100c20f00425]
set_option maxHeartbeats 0 in
theorem cap_l_8_20 : LevelM cap_T cap_d_8_20 := capStep cap_l_7 (decHints cap_H 188 [0x70dfe91dfc12df08,0xf2a1df0e0491df84,0x80f1841838841a1d,0x6191df41f22df0e1,0xf88cd0e848818841,0x291df48032df922d,0x841830802a1df080,0xe2100383141e4df3,0x3d1df560161df8d4,0xf227af8d3e250e20,0xdf200432df58c71d,0xd1df5112112253a1,0x32df582212512114,0x30e1254a1df28d15,0x1330b04b382b0e81,0x1e86a1df21128686,0x80370df0b0b0882b,0xa1df805a1dfc12df,0xd70df30cc1df807,0xb3406e21ef2b33bc,0x37e21ef0d1df1330,0x11e4df61]) (by decide +kernel)
def cap_d_8_21 : List EntM := decD cap_WS 256 8 [0x814100cf00425,0x814100c20480425,0x8100c20480425,0x814100c480425,0x8100c9c200425,0x8141028200425,0x81028200425,0x8141034200425,0x81034200425,0x814107c0c200425,0x8107c0c200425,0x81410e40c200425,0x810e40c200425,0x814bc100c200425,0x8bc100c200425]
set_option maxHeartbeats 0 in
theorem cap_l_8_21 : LevelM cap_T cap_d_8_21 := capStep cap_l_7 (decHints cap_H 261 [0x824df02b0bcd70df,0x22dfd12df000b00,0xf49a1df4411ef2e0,0xb3a2b34ecc5f418,0xf70dfc5f6eaf1363,0xb0a5f351df2b75f4,0x70dfba1df912df00,0x1bf4ea1df0bff9ff,0xcf21ef344b31b1df,0xf21ef3cf21ef42b3,0x3eb0e30b349e3dfd,0xffcf03afeb1df064,0xf1e1df0dd1df00fa,0xf4b1df04e1dfba1d,0xdf6b1df95f602d4a,0x1df2d0e0431df9b1,0x67b1df931df60fb,0x2d60d71df600ecf0,0x2d08e1df8b1df0e6,0x402e40b4bb1df60,0xc1df404b1df4f9f4,0x40c1df40b0b01e41,0x487f00477f42c1df,0x10f4004e71df40,0x73f40bf18f5f1df4,0x4c1df0b0f004af0,0xbc04dc1df04b1df4,0xb00b030042b1e033,0x402dfea1df1c0400,0xf011e4df00b4af00,0x409c1df1d1dffc1d,0x32b10ac1df3bc410,0x61df00b11522df14,0xc030c1dfcb1df04a,0x610e3b61df3a4a3e,0x3113db1df301e4df]) (by decide +kernel)
def cap_d_8_22 : List EntM := decD cap_WS 256 8 [0x81440100c200425,0x840100c200425,0x680814100c200425,0x5c0814100c200425,0x300814100c200425,0x878100c200425,0x6808100c200425,0x5c08100c200425,0x3c08100c200425,0x3008100c200425,0x2c08100c200425,0x814100c9c0425,0x81410280425,0x81410340425,0x810340425]
set_option maxHeartbeats 0 in
theorem cap_l_8_22 : LevelM cap_T cap_d_8_22 := capStep cap_l_7 (decHints cap_H 273 [0xc5f11f41c1df447c,0x14bb1432b1451df4,0x4610b16b1df112df,0x1df8142c1df4b7c4,0x11ef41813c1df42b,0x95f43b1df122df44,0xf9c1df6c1df4c1df,0x4433eb4bc1df2d1d,0x10b5c1df4eb6432b,0xaf2211ef14480df4,0xdf622df42b481df6,0x310b07b1df4b3d22,0x1132b1a6413160df,0x1e4610b1643f22df,0xeaf1341412b1e44b,0xf171f4160b18b1df,0x2df612b0ea34a31d,0x1df671f43132dfa2,0x2b5e40b7c1df60bb,0xdf1bf449a1df4b0f,0x8c1df409b1df41b1,0xb4344b4402d1df0b,0xbbb43ebbb30b0442,0xbf408d1df46d1dfe,0x1df00531df41c402,0x1afed1df0de1dfcd,0xdf0e0741df02e1df,0xe0f71df0371df271,0xe1dfbd1dfad1df0,0xdf01e1df005e1df0,0x1dffd1dfae1df6e1,0xe1df40b0b443bf7e,0xf4404a7f02f1df4e,0x1df04081df04471d,0x5f1df400b0f00ad,0x41f1df0f1df4f1df,0xdf00b0631dfbf1df,0x97f06f1df2affe1,0xdf00bd1df00e7f0e,0xaf1df09f1]) (by decide +kernel)
def cap_d_8_23 : List EntM := decD cap_WS 256 8 [0x814107c0c0425,0x8107c0c0425,0x81410e40c0425,0x814bc100c0425,0x81440100c0425,0x87814100c0425,0x680814100c0425,0x5c0814100c0425,0x3c0814100c0425,0x300814100c0425,0x2c0814100c0425,0x3c08100c0425,0x2c08100c0425,0x858180c201c046d,0x8180c201c046d]
set_option maxHeartbeats 0 in
theorem cap_l_8_23 : LevelM cap_T cap_d_8_23 := capStep cap_l_7 (decHints cap_H 334 [0x1e042b004370dfbc,0x3e01e4df00bad1df,0xdf1c40222dfe12df,0x1e0502df202df602,0x302dfd31df1e0bc,0x1e4df1e0bd1dfbe,0xdf00232dfb22df2e,0x2b00c02df4bc702,0xf802df01c43e00b0,0x61df4651df13370d,0x1df2bd61dfc61df8,0x1df01e4dfed1df57,0xfee1df00bce1dfbe,0xdf0e0632df40fe1d,0x11fe02dff12dfb02,0xdf2b74f751df4c5f,0xdf11f0b0fd1df671,0xdf912df01f1df0f1,0xeb212df012df4202,0x1df4eb1e1df2b2e4,0xf41c400b6bf4eb5f,0x41df4480df4712d,0x581df5af67f141df,0xf1df480df2e1df2b,0xf0302df0b06f1df2,0xfe22df722df4f12d,0xfc12df481160df11,0x3e1df2bdafaaf55,0x1c1c00b049f3f1df,0xf032df922df87dbb,0xdf2b1e44b1e4312d,0xdf0b0473f480f4e1,0x2df1440122df4402,0xdf71f3c44bb0e411,0xdff12df4e31df632,0x781df971dfbafa51,0xae1df6e1df71f2b,0xef1df0af1df4f1df,0x2df602df00bdf1df,0x32dfc22df322df70,0x512df612df412df3,0xdf4b0f7e1df2b5e4,0x2df0bff1df404bf1,0x12df440322df450,0x1480f80f0e4212df,0x80f44d22df622df4,0xf0e414561df4b7f,0x14180f180f8e1df8,0xcd1e41132dfa22df,0xf722df4e02df401f,0x49af4d7f01f4e22d,0xbf01f4881df44b5f,0x2df0b0fcd01fcd3,0x22df802df4002df1,0x2df40902df332dfc,0xdf832dfa32df9dd3,0x9d732df313ec3932,0xdff32df9d3ce21ef,0x19db32df139d3026,157]) (by decide +kernel)
def cap_d_8_24 : List EntM := decD cap_WS 256 8 [0x810180c2004656d,0x8180c201c056d,0x810180c20056d,0x8180c201c0609,0x810180c200609,0x8180c201c0695,0x50180c201c0695,0x8180c201c060d,0x814180c1c060d,0x814100c0572,0x81410280492,0x81410340492,0x8b0100c0492,0x814100c05ba,0x3c0818201c0496]
set_option maxHeartbeats 0 in
theorem cap_l_8_24 : LevelM cap_T cap_d_8_24 := capStep cap_l_7 (decHints cap_H 134 [0xe76b342dfb34df1,0xf06000e700171101,0xf710442df701542d,0x3f4b4b83f39c3383,0x3642df4b49c9c338,0xb6b0e070600774b7,0x29c9c774e07eadfd,0x42df4b1b1e24b4b7,0xef28f1b30b34b227,0x61b60675f6b65411,0xaf605411ef0e92df,0x5411ef446b400b03,0xf132bcb377f443f0,0xb30b3ad65411ef7b,0x4405411ef2b43434,225184]) (by decide +kernel)
def cap_d_8_25 : List EntM := decD cap_WS 256 8 [0x3c081018200496,0x5c0818200496,0x300818200496,0x81410200496,0x814100496,0x818481c04608a,0x840181c04608a,0x8141004608a,0x81820481c048a,0x81418481c048a,0x84018201c048a,0x81440181c048a,0x8141020048a,0x81410048a,0x501820a41c043a]
set_option maxHeartbeats 0 in
theorem cap_l_8_25 : LevelM cap_T cap_d_8_25 := capStep cap_l_7 (decHints cap_H 93 [0xa3e0a3e096fa8bf0,0xa9e068fa0ab42df0,0xfe0ecffcfa08bf,0xfa42df842dfb42df,0xb3bdf2b3bdf2741d,0x3df1e46b400c42df,0x22841df4c42df48d,0x22e42df247fd42df,0xe4045d85ff42df,0x42df04d42df400e4,0x40044043e087f4e,0x97fa7f4f42df0040,33019]) (by decide +kernel)
def cap_d_8_26 : List EntM := decD cap_WS 256 8 [0x81418a41c043a,0x3c18a41c043a,0x501820cc1c043a,0x5018d0201c043a,0x501a98201c043a,0x8f418201c0439,0x85818201c043a,0xa9c18201c043a,0x81418d01c043a,0x2c0840181c043a,0x814dc181c043a,0x3c08b0181c043a,0x8b414181c043a,0x81440101c043a,0x3c08101848043a]
set_option maxHeartbeats 0 in
theorem cap_l_8_26 : LevelM cap_T cap_d_8_26 := capStep cap_l_7 (decHints cap_H 61 [0xdfa1e8151df80a2b,0xffbdb0fbf8f88252,0x5542f7eadffb44ad,0x2050df542f0e542f,0x5152dfdd55352df5,0x2df0252df0ba7b3b,0x2df452df2bfc7b73,0x251df80652df2b55,0x2bcb952df2b752df,0x752dfa0]) (by decide +kernel)
def cap_d_8_27 : List EntM := decD cap_WS 256 8 [0x8141048043a,0x81018d020043a,0x8b4101820043a,0x814401020043a,0x8b01020043a,0x814109c043a,0x8144010043a,0x8781410043a,0x5c081410043a,0x3c081410043a,0x30081410043a,0x2c081410043a,0x81440100c049a,0x3c0814100c049a,0x2c0814100c049a]
set_option maxHeartbeats 0 in
theorem cap_l_8_27 : LevelM cap_T cap_d_8_27 := capStep cap_l_7 (decHints cap_H 173 [0x8f2b28fd42dfa6c0,0x351df4a00e28f2b2,0xdf952df0c452df0c,0x6bdf4428f2bcbe42,0xcb0b2e7bfa451df7,0xb4040cb0752df50b,0xeb229df44eb044e2,0xc0842df4404452df,0x2bcb2b6bcbf42df6,0x51df552df4a00ecb,0x42b42b1e4040407,0xb5e037f0e4952df4,0x5f4652df81e02b02,0xa2b42b2e4048bf5,0x42df0015f4b7f2e4,0x52df0e02b02b7e0b,0xe3faa51df4852dfa,0xb42b2e40404a42df,0xf4552df440a52df2,0x4dfa1842dfe5f4d7,0xd14df41a8bfa2bd1,0xa42df06f561dfa2b,0xf02bd14df402d2df,0xa3f9afc52d]) (by decide +kernel)
def cap_d_8_28 : List EntM := decD cap_WS 256 8 [0x3008140c049a,0x814100c05da,0x81834481c0462,0x8180ca41c0462,0x84018341c0462,0x8dc180c1c0462,0x840100c1c0462,0x814100c480462,0x8141028200462,0x840100c200462,0x81410280462,0x81410340462,0x81440100c0462,0x840100c0462,0x5c0814100c0462]
set_option maxHeartbeats 0 in
theorem cap_l_8_28 : LevelM cap_T cap_d_8_28 := capStep cap_l_7 (decHints cap_H 123 [0xb0084f010b42df00,0xfc52df00d14df1b2,0xb16b1b10b166faba,0x8bdfb3bdf274f6b6,0xfb3bdf2b3bdf92b7,0x62dfb3bdf82bf52d,0x2df2b3b3bdfcb2b0,0xf78bdf8d3df2b4d4,0x78bdf7cbdf0e06a5,0xabdf2be42dfadfaf,0x2e04b7cbdf8d3df8,0xd3df2e0f92df6b1b,0x1dfd52dfe52df008,0xb400b5d04371df27,0xf52df048d3df3e46,0xb42b1f42df471df4,0x671dff52df8d3df2,0xc2df42bcb2bc42df,0x3bdfcb2bcb84fcb8,0x3df1b180d52dfcbb,0xaaf062df2b8d]) (by decide +kernel)
def cap_d_8_29 : List EntM := decD cap_WS 256 8 [0x300814100c0462,0x814100c05e6,0x30081828200466,0x8141028200466,0x8141034200466,0x81410280466,0x81410340466,0x81530100c0466,0x91414100c0466,0x87814100c0466,0x300814100c0466,0x2c0814100c0466,0x814100c0576,0x814100c058a,0x814100c05b2]
set_option maxHeartbeats 0 in
theorem cap_l_8_29 : LevelM cap_T cap_d_8_29 := capStep cap_l_7 (decHints cap_H 134 [0x8d3df1b6b3d2df00,0x1df162df0e52df2b,0x4b4b2b0b0042cf97,0xdf440441b84f4414,0x82df6d8f262df5c6,0xf46bd71dfb34df6a,0xe0e71dfb34df78bd,0x92df6b3a2df1b6b0,0xf16ddf0b34df0e0b,0x46b1e0f71df262d,0x1df306df0b34df04,0xdf06bb34df1e7f08,0x1dfcaf0b34df1342,0x157f10b34df1b1c2,0xdf63f0262df5c6df,0x1b10b1f5fb5f0b34,0x10b1daf001012b41,0xe0446b0e42b44b1b,0x4f002b46b1b2b0b0,0x781df1e01b8]) (by decide +kernel)
def cap_d_8_30 : List EntM := decD cap_WS 256 8 [0x840180c1c054a,0x814100c054a,0x50188020481c06,0x50187020481c06,0x90c1984481c06,0x8781834481c06,0x2c081834481c06,0x8141034481c06,0x81418a8481c06,0x8141870481c06,0x180c21a01c05,0x8141834a41c06,0x2c180ca41c06,0x50188020d41c06,0x50187020d41c06]
set_option maxHeartbeats 0 in
theorem cap_l_8_30 : LevelM cap_T cap_d_8_30 := capStep cap_l_7 (decHints cap_H 61 [0x44b1b00b004362df,0x2df46b0e484f442b,0xf02972df881df436,0xfc72df6c81dfd82d,0x52dfec331133d81d,0xe133f72df5e32520,0x82dfec5962df1e32,0xf993d3d8e81df800,51]) (by decide +kernel)
def cap_d_8_31 : List EntM := decD cap_WS 256 8 [0x50188020cc1c06,0x2c180ccc1c06,0x8b028201c06,0x85818e0201c06,0x8b01a80201c06,0x8c58180c201c06,0x50f40c201c05,0x2c50f40c201c05,0x8141834d01c06,0x8141835001c06,0x8144010281c06,0x3c081410281c06,0x2c081410281c06,0x300814281c06,0x8784018341c06]
set_option maxHeartbeats 0 in
theorem cap_l_8_31 : LevelM cap_T cap_d_8_31 := capStep cap_l_7 (decHints cap_H 96 [0x6a623f993d3ddb99,0x670df60f6670df0e,0x32df0072df0682df,0x2df03d0882df0068,0x2df4a0df1e119f93,0x4a0dfde19db11515,0xf9ca0df2e1955119,0x81dfc82df119c62d,0x1b1b0091dfd82dff,0xf191df7e3df61b06,0xf62df01b00a2dfdb,0x4df01b022f291df0,0xdf01b01b1b01b082,0xf1b491dfe62dff62,0xda2dff4]) (by decide +kernel)
def cap_d_8_32 : List EntM := decD cap_WS 256 8 [0x2c084018341c06,0x814dc18341c06,0x8b41418341c06,0x9441418341c06,0x8144010341c06,0x8144018a81c06,0x8b41418a81c06,0x8144018701c06,0x2c084018701c06,0xd80840180c1c06,0x2cdc180c1c06,0x3c58180c1c06,0x814f40c1c05,0x2c0814f40c1c05,0x81458100c1c06]
set_option maxHeartbeats 0 in
theorem cap_l_8_32 : LevelM cap_T cap_d_8_32 := capStep cap_l_7 (decHints cap_H 79 [0x91df80fa2dfea2df,0x2b2df791df1b2df6,0xda2df2b2df0891df,0x2df8b2df7b2dfc9f,0xc2dffb2dff91dfeb,0x2f83d876bdf3d188,0xec2df3d33d252dfa,0x2df3d13d1072df3d,0xdf1138f1b32dfa3,0xdae122112352df59,0xe10e27e12172df8,0x1b31e12272df28d2,0xf872df030e62df1b,0x1a1dfc32d]) (by decide +kernel)
def cap_d_8_33 : List EntM := decD cap_WS 256 8 [0x2c3014100c1c06,0x814100dbc06,0x814100e1406,0x81828214c06,0x814100d4c06,0x2c0814100cf006,0x8141034204806,0x3c081018284806,0x81410284806,0x81410344806,0x8110c0c4806,0x814107c0c4806,0x2c0814100c4806,0x3c14100c4806,0x2c14100c4806]
set_option maxHeartbeats 0 in
theorem cap_l_8_33 : LevelM cap_T cap_d_8_33 := capStep cap_l_7 (decHints cap_H 137 [0x1df0872df0f62df0,0xb32b0b312f4cf2a,0xb44341b1b3eb34b3,0xeb2b4b4b0b001b40,0x4742df1b441b1b1,0x1b4b0b100b1000e7,0x8a1df101b1b2b1b1,0x76bdf449df04d2df,0x92df18f4b3f9a1df,0x7a2df1b662d6a069,0xba1dfb72df6a72df,0xb078bdfd42df46b,0xf4b0fa72df3b2df0,0x330ddf28f2b0bff9,0xdf9d346972df2b2b,0x3dfe72dfa72df2c2,0x72dfea1dfd72df9d,0xaf4434664c3f1bfc,0xb72df1d2df476f4e,0x6f41b1df4d72df44,1]) (by decide +kernel)
def cap_d_8_34 : List EntM := decD cap_WS 256 8 [0x3c10180ca406,0x814100ca406,0x3c10180ccc06,0x814100ccc06,0x8101829202006,0x8101828d02006,0x81829002006,0x8110d842006,0x81410842006,0x8101a7c282006,0x8b41018282006,0x150081018282006,0x93018282006,0x8b818282006,0x303c0818282006]
set_option maxHeartbeats 0 in
theorem cap_l_8_34 : LevelM cap_T cap_d_8_34 := capStep cap_l_7 (decHints cap_H 107 [0xe6f13d6ec2df3d3a,0xf601331b30b3a2b3,0xdf3d3a2b1df8082d,0xb3a2b359f13d6ec2,0xdf182df601331b30,0x2dfa82df3b1df382,0xdf448c0e768ca7b8,0xf00972df5d0e478b,0x2df1e078bdf0e043,0x3f482df00f82dfa7,0xdf58ddf4af4b1df4,0x6e92df7d92df7392,0xf7703a2df060a9f6,0x8c67a2df8c6a442d,0xf69f8a2df721df77,243]) (by decide +kernel)
def cap_d_8_35 : List EntM := decD cap_WS 256 8 [0x3c5c18282006,0x303c18282006,0x8110c282006,0x8144010282006,0x8b010282006,0x3c081410282006,0x2c081410282006,0x300814282006,0x8144010342006,0x84010342006,0x5c081410342006,0x30081410342006,0x8b41018a82006,0x81410a82006,0x3c081018802006]
set_option maxHeartbeats 0 in
theorem cap_l_8_35 : LevelM cap_T cap_d_8_35 := capStep cap_l_7 (decHints cap_H 124 [0xf6860df0e6860dfa,0xdf860df6a901df60,0x1df17f6860df6aa2,0xb58ddf00d1f6b0,0x43f492df00e6060b,0xf0ba66b1df76bdf6,0xf0e6992df60b670d,0xdfd3f8b1df66670d,0xdf76bdf582df0b72,0xdf662d6a06c4f9b1,0x482df1b6aa2df8a2,0xf6bb1df95f6582df,0xdf76bdf44f70df25,0x78bdfe42df43f1c1,0x3f4043f4da2df11f,0x82df80b0f0b43f4,0x4411ef3c1df60f04,0x482df4182df4b2df,0xf7cf4c1df782df00,0x46eb6ebeb0e48b2d,0xbb2df5c1df460b0b,127]) (by decide +kernel)
def cap_d_8_36 : List EntM := decD cap_WS 256 8 [0x81410802006,0x81410702006,0x812a00c2006,0x2c08107c0c2006,0x3008147c0c2006,0x3cb0100c2006,0x81458100c2006,0x858100c2006,0x8c0814100c2006,0xec14100c2006,0x8c14100c2006,0x2c3014100c2006,0x814100e1806,0x814100d2006,0x814100cd006]
set_option maxHeartbeats 0 in
theorem cap_l_8_36 : LevelM cap_T cap_d_8_36 := capStep cap_l_7 (decHints cap_H 174 [0xbbb2df61b606006,0xe47c1df6c1df60,0x43f00b04c72df404,0x64b90f37bf8c1df4,0x4e0f0d72df490f9b,0xf43c2df4411ef26f,0x2f9c1df4e0f0482d,0xac2df345f156535c,0x32df982df0782df0,0x31b026dfa3bc1dfe,0x82df6ec2df134b9d,0x2dfd32df882df9b6,0xf0435d2dfe72dff3,0x329ffc1df376bd,0xdfcc1df306136303,0xf282df4e0ccf10d1,0xc1df882df1e06d2d,0xdf4f0df39f1d1dfd,0xe0f582df382df449,0x8f8cf2d1df0982df,0x4beb2b0b00442b44,0xb10b142b44040414,0xdf44a82df42b44b1,0x30b31452df2b35d1,0xdfc82dfb82df431b,0x6d1df41b81b]) (by decide +kernel)
def cap_d_8_37 : List EntM := decD cap_WS 256 8 [0x814100d0006,0x81410289c06,0x81410349c06,0x814108406,0x81411dc2806,0x81440102806,0xa7414102806,0x87814102806,0x5c0814102806,0x3c0814102806,0x15c0814102806,0x300814102806,0x2c0814102806,0x3008142806,0x81440103406]
set_option maxHeartbeats 0 in
theorem cap_l_8_37 : LevelM cap_T cap_d_8_37 := capStep cap_l_7 (decHints cap_H 234 [0x1b3eb31b30b3a2b3,0xb07d1df83d82df1b,0xeb7e3df1b1beb001,0xbb82dfeb229df01b,0xe48d1df1b01b01,0xfeb78bdf44eb04eb,0x2bf460f4004c82d,0x92dfe82df192dfde,0xb1e0bd1dfad1df0,0x2d02d392dfeb0beb,0x2df06b842dfdd1df,0x2df1b0e82df2d0d5,0x92df5a2df7a2df4a,0xdf2e0fd1df692df5,0xdc92df2deb0b0d7d,0xb00b21df2d0e1df2,0xdf1bd92df1b01b01,0xb0824df027f1b1e1,0x2df71f2e1b01b001,0xbf3e1df1b792df0a,0xf62d02df82df06b8,0x92df1b0aa2df8a2d,0xf8e1df4e1df64f04,0xdf2e016ddf079f44,0x1f71f1b0b71f0eb6,0x1df2d892df1a2df7,0x1b1b001b01b005e,0xe1df1ba92df2a2df,0xdf06ba42df04f1b6,0xd0292df01a2df092,0xba2df9a2df2a2df2,0x1df692df592df1b0,0x42df058f46f3bf7e,0xba0262df0e52df0b,0x2df71f02d192df01,0xa2dfba2df9a2df5a,0xdf35fb6fae1df1b6,0xe82dff52df46bf42,0xa2df3b2df0b0f0b0,0xf1df0f1dfea2df4d,1]) (by decide +kernel)
def cap_d_8_38 : List EntM := decD cap_WS 256 8 [0x87814103406,0x5c0814103406,0x3c0814103406,0x1b40814103406,0x300814103406,0x2c0814103406,0x8781410a806,0x81410a806,0x814108006,0x300814108006,0x814107006,0x2c0814107006,0x81440107c0c06,0x3c0814107c0c06,0x2c0814107c0c06]
set_option maxHeartbeats 0 in
theorem cap_l_8_38 : LevelM cap_T cap_d_8_38 := capStep cap_l_7 (decHints cap_H 207 [0x1b2dfda2df4000e4,0x400121df45f1df44,0xf3f1df4fa2df85e0,0xb2df40f82df0e449,0x473f4404443f4404,0xdf0e040306df054f,0xfb0f40bb0f0e0bf5,0x192df0040e09f1d,0x1df40b2df5b2df5e,0xe4d2fe2faf1df4f,0x2df4405b2df092df,0x1b4488f4bf1df4ea,0xb41b8b2df41bebeb,0x40441b0400221df1,0xb0e0eb0bebeb0beb,0x1e06bf47b2df1b0e,0xb01b3e01b0b2e01b,0xdf1dfcb2df9b2df1,0x1b0071f1b01b0e0,0xf1df1bab2dfdb2df,0x400e4040032f1be,0xeb2df0040e040b1e,0xdf0e4002dfff1df4,0xb2df4400c2df4292,0xe82df0cf4102df4f,0x3df2c2df7c2df9d1,0x82df202df1c2df9d,0x1143c2df415d2dff,0xdf0092dff6f402df,0xdf1c2df44c2df6d2,0xebf502]) (by decide +kernel)
def cap_d_8_39 : List EntM := decD cap_WS 256 8 [0x3008147c0c06,0x2c081410e40c06,0x300814e40c06,0x2c081411600c06,0x8161c100c06,0x81530100c06,0x8b81440100c06,0x8781440100c06,0x30081440100c06,0x2c081440100c06,0x3c1440100c06,0x2c1440100c06,0x2c0840100c06,0x814dc100c06,0x3c08b0100c06]
set_option maxHeartbeats 0 in
theorem cap_l_8_39 : LevelM cap_T cap_d_8_39 := capStep cap_l_7 (decHints cap_H 143 [0xe4df00192df00400,0xdf602df44c2df011,0x14c6df003f24f702,0x14c6df1098f802df,0x14f4c6df104c6df0,0xdf6d2df0292dff2f,0xe42c0df902df45c2,0xb2b440b01b01b2b0,0xb0e04642df1b1b1e,0xb01b03a2df1b02,0xf1b1b2b1b6c2df10,0xdf4a2dff02df542d,0xdfda2df821df16b2,0x5a2dfd9f9d3df7b2,0xdfea2dfa6f19b2df,0x92df4fbf012dfeb2,0x499f4112df441644,0xc2df1d2df44592df,0x552dfb2f4212df41,0x1fb2df692df362df,0x2df062df2b1652df,0x1026dffa2df0b179,0xbdf1800e1229df1b,0x2df1752df312df76,0xacac199]) (by decide +kernel)
def cap_d_8_40 : List EntM := decD cap_WS 256 8 [0x81458100c06,0x30081458100c06,0x91414100c06,0x878b414100c06,0x8b414100c06,0x94414100c06,0xa0414100c06,0x8b814100c06,0x1500814100c06,0x1640814100c06,0xd80814100c06,0x2c5c0814100c06,0xec0814100c06,0x303c0814100c06,0x18c0814100c06]
set_option maxHeartbeats 0 in
theorem cap_l_8_40 : LevelM cap_T cap_d_8_40 := capStep cap_l_7 (decHints cap_H 237 [0xdf162df2b6b852df,0xb2df0b0ca2df0a92,0xc2df11b1b0026df0,0x2dfdc2dfcc2df00b,0x12df142df042df0d,0xb2df06a2df512df4,0xf242df1bfc2df00a,0x92df2b0e46cf612d,0xf442b11b00b0404b,0xb8b2dfd21df4422d,0x2df12b1952dfe9f1,0x181bdf0b11b2dfd9,0x2b1a712df4411b1b,0x11b4b10b12b2df1b,0x2b44812df1b18eb,0xf44144b6eb110b14,0x2b6baaa21df4522d,0xb03b2df7a2df1b2d,0xdfeb9d12c2df0b01,0x1df1b912df1b11d2,0x4df4e92df2b0e492,0xb9f2e41b160b1c3,0xb0e0a9bdf002b0e,0x49c2df2d2df1b2b0,0x2b0e4b11dfab12df,0xb040c34df4f92df,0x2b8c2df41b03d2df,0xa11df4822df442b4,0x1053f922df1b0e10,0x1b1610b101002b10,0x2dfd12df414d2df1,0xb0e14c6dfbb2df8a,0x2b44e8f89fa22df1,0xb4b1b1b4b40b141b,0x78f1b41b229df1]) (by decide +kernel)
def cap_d_8_41 : List EntM := decD cap_WS 256 8 [0x8c0814100c06,0x2c300814100c06,0x1c00814100c06,0x3c5c14100c06,0x2c5c14100c06,0xec14100c06,0x303c14100c06,0x8c14100c06,0x2c3014100c06]
set_option maxHeartbeats 0 in
theorem cap_l_8_41 : LevelM cap_T cap_d_8_41 := capStep cap_l_7 (decHints cap_H 148 [0xf1b0e00b4e02b1e0,0x12df49d6d2df7c2d,0x8f0df9f0dfb22dfe,0x4c6df0cb2df9a2df,0xdfc22df1b0dc2df0,0x1b041b2b44a8fee0,0x16186802f1b440b0,0x22df80118229df1e,0xe80a2df8611df1f,0xf808176bdf1880cd,0x10061e056f8032d,0x2df16160010e060e,0xa2df62daa022df4d,0xcd163c2df64b2dfa,0xdf061ec2df6ac2df,0xf6dcfbcf132df122,0xd2dfbc2df04fe034,0xdfcbf232df222df6,0xfcdc52dfa52df7f0,0xdf5b2dfba2df2a2d,0xdf04c2df0c2dfdb2,0x2dffc2dfcc2df5c2,0xdf322df06d2df00d,0x8fcc0dfd6fc6f332,12]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_8 : List EntM := (((((cap_d_8_0 ++ cap_d_8_1) ++ (cap_d_8_2 ++ (cap_d_8_3 ++ cap_d_8_4))) ++ ((cap_d_8_5 ++ cap_d_8_6) ++ (cap_d_8_7 ++ (cap_d_8_8 ++ cap_d_8_9)))) ++ (((cap_d_8_10 ++ cap_d_8_11) ++ (cap_d_8_12 ++ (cap_d_8_13 ++ cap_d_8_14))) ++ ((cap_d_8_15 ++ (cap_d_8_16 ++ cap_d_8_17)) ++ (cap_d_8_18 ++ (cap_d_8_19 ++ cap_d_8_20))))) ++ ((((cap_d_8_21 ++ cap_d_8_22) ++ (cap_d_8_23 ++ (cap_d_8_24 ++ cap_d_8_25))) ++ ((cap_d_8_26 ++ cap_d_8_27) ++ (cap_d_8_28 ++ (cap_d_8_29 ++ cap_d_8_30)))) ++ (((cap_d_8_31 ++ cap_d_8_32) ++ (cap_d_8_33 ++ (cap_d_8_34 ++ cap_d_8_35))) ++ ((cap_d_8_36 ++ (cap_d_8_37 ++ cap_d_8_38)) ++ (cap_d_8_39 ++ (cap_d_8_40 ++ cap_d_8_41))))))
set_option maxRecDepth 16384 in
theorem cap_l_8 : LevelM cap_T cap_d_8 := (LevelM_append (LevelM_append (LevelM_append (LevelM_append (LevelM_append cap_l_8_0 cap_l_8_1) (LevelM_append cap_l_8_2 (LevelM_append cap_l_8_3 cap_l_8_4))) (LevelM_append (LevelM_append cap_l_8_5 cap_l_8_6) (LevelM_append cap_l_8_7 (LevelM_append cap_l_8_8 cap_l_8_9)))) (LevelM_append (LevelM_append (LevelM_append cap_l_8_10 cap_l_8_11) (LevelM_append cap_l_8_12 (LevelM_append cap_l_8_13 cap_l_8_14))) (LevelM_append (LevelM_append cap_l_8_15 (LevelM_append cap_l_8_16 cap_l_8_17)) (LevelM_append cap_l_8_18 (LevelM_append cap_l_8_19 cap_l_8_20))))) (LevelM_append (LevelM_append (LevelM_append (LevelM_append cap_l_8_21 cap_l_8_22) (LevelM_append cap_l_8_23 (LevelM_append cap_l_8_24 cap_l_8_25))) (LevelM_append (LevelM_append cap_l_8_26 cap_l_8_27) (LevelM_append cap_l_8_28 (LevelM_append cap_l_8_29 cap_l_8_30)))) (LevelM_append (LevelM_append (LevelM_append cap_l_8_31 cap_l_8_32) (LevelM_append cap_l_8_33 (LevelM_append cap_l_8_34 cap_l_8_35))) (LevelM_append (LevelM_append cap_l_8_36 (LevelM_append cap_l_8_37 cap_l_8_38)) (LevelM_append cap_l_8_39 (LevelM_append cap_l_8_40 cap_l_8_41))))))
def cap_d_9_0 : List EntM := decD cap_WS 256 9 [0x814180c201c044d,0x8180c201c044d,0x3c08180c201c044d,0x5008180c201c044d,0x2c08180c201c044d,0x50180c201c044d,0x2c50180c201c044d,0x814180c1c044d,0x2c0814180c1c044d,0x810180c201c0445,0x8180c201c0445,0x5c08180c201c0445,0x5008180c201c0445,0x3008180c201c0445,0x50180c201c0445]
set_option maxHeartbeats 0 in
theorem cap_l_9_0 : LevelM cap_T cap_d_9_0 := capStep cap_l_8 (decHints cap_H 464 [0x1e3f58283e21e122,0xc3f256331ef28d82,0x8f125248f28d216f,0x890df01f22810e28,0x890df21210cf90e1,0xc101f0e12125233f,0xf13c2121ebf113c3,0x11223c91913c5112,0xe1921120e15210e2,0x2db9dbdb190e1920,0x219b3f3c919e0f3c,0xf4431ef5993f993f,0xe21951e20e12291,0x9a0df9599258f28d,0xdf3cb8f593f93f95,0x93f0e5e0f98f9482,0xe0f5e0f9db0e523f,0xc0df9e0f3c3c593f,0x9c4f26f3c0e593f2,0x9582df51e993f3c5,0xf993f559e0f95955,0xc90df01f280e2946,0x8f2992df3ccc0df5,0x5222fc90df2856fa,0x8f3c801f82a2f0e2,0x5c8fd4f82866f3c6,0x1fc90df2b2f8d3c,0xf50e2e4f53f3c3c5,0x22881cf582e2a92d,0x702e7252fbf28d,0xb1f05431ef70767,0xbd0df7067135f067,0xfbc767b6f7077107,0xd8f00176d1091113,0xd7176d176d1910e0,0xf117d7d1bc176d17,0x1a12e76d919100c2,0x1719717118c17117,0x6d9db90edb191997,0x7d76d9196d907d6d,0x791f109090919d1f,0x7198c976d670ea1e,0xf9d2f8c09977cf70,0x4f8caa0dfbc9ad0d,0x63f002cf06d0090,0xe06d08c6d09db0e,0xcf7d7d0bc096d07d,0x90e08cf93]) (by decide +kernel)
def cap_d_9_1 : List EntM := decD cap_WS 256 9 [0x3050180c201c0445,0x810180c200445,0x300810180c200445,0x8180c201c0581,0x8180c201c04568d,0x818201c043855,0x3c0818201c043855,0x180c20481c0455,0x810180c201c0455,0x814180c201c0455,0x5008180c201c0455,0x2c08180c201c0455,0x1a8180c201c0455,0x5c180c201c0455,0x503c180c201c0455]
set_option maxHeartbeats 0 in
theorem cap_l_9_1 : LevelM cap_T cap_d_9_1 := capStep cap_l_8 (decHints cap_H 438 [0xc98c6d6d90edb1e9,0x670795cf90925f98,0x8f7ee0df8c13fbc7,0x74cf1e0f4f00600e,0xf7d34f7d6bc60f3f,0xe009f6cf67e2f6c6,0xd0bc0703f32f13f0,0xc670ea2e714f07d7,0x24f713f70e6d6f8,0xe1717a6f8c7f2f7,0x370e352f152f1717,0x13112524f0df62f1,0x1313737f0df73733,0x329f1e162f51339f,0xdf125262f21f6f12,0x6431ef6431ef1b01,0xdf8d272f97adf1e1,0xf0df2dd2912158f0,0x6fdd832df5228228,0xdd78f52dd9f0df89,0xf20f2220f220fdb,0xf82820f220f20f22,0x86f25f8fdb805f36,0x252215fdb52cbfdd,0x550e288520f5e2dd,0xe13972df310e3112,0xf7e3252cbfec3e32,0xc538f1e317f1e399,0x206f36f70f132e1e,0xf1e17331ef5bf0e1,0x870df31354f3c1dc,0xf165b3c62f59fe6f,0x50e11e2135b2e1d3,0x6331ef20e13b11df,0x28d138f13a811ef1,0x91db34e15b15269f,0x113113c13113c2db,0x1f4431ef193a0df9,0x28d1213150e23e19,0x32e11e31192901df,0xbcf5e325296fec1e,0x112e3ec53379f4e3,0xf80df13111e35e13,0x11331311800f8f8f,0xf13344f1313dcf13,0x1d3f1e15bf00f176,0xe191350e1591531e,0x90e190]) (by decide +kernel)
def cap_d_9_2 : List EntM := decD cap_WS 256 9 [0x50180c201c0455,0x814180c1c0455,0x3c0814180c1c0455,0x810180c200455,0x3c0810180c200455,0x8180c201c0569,0x8180c9c201c0475,0x810180c201c0475,0x814180c201c0475,0x878180c201c0475,0x8180c201c0475,0x87814180c1c0475,0x814180c1c0475,0x87810180c200475,0x810180c200475]
set_option maxHeartbeats 0 in
theorem cap_l_9_2 : LevelM cap_T cap_d_9_2 := capStep cap_l_8 (decHints cap_H 490 [0x482df3c119191e19,0x3a0dfa1f1a1f1319,0xe19dba1f5a1f15f,0x1d3f913c3c13a0df,0x3a0df3c59313c515,0x92df3c112120e129,0x6f490df2179f1129,0xf3c180f1210e2528,0xf544f1121a9f3c54,0xc3c180f1207f8d80,0x121215b0e1245f13,0x120e152120e1b9f5,0xf1153c151511521e,0xf05f870df70f1bc,0x170f170fdbf70f57,0x151a9f3cb11df515,0x89f870df5bf5199f,0x1df13c3c15bf15bf,0x470f150e1a11df61,0xccf51551acf1b9f5,0xf131333e13131151,0xe311250f220f330d,0x1313113821df1310,0x330df50f133721df,0x27327331e765f1e1,0x70330e757370e373,0x670b1f037076700,0x27107f21df70731c,0x5621c209c1e2330e,0xaf03eb071c2375f,0xe7215eb031df202,0x57131df702727223,0xeb702931df79c771,0x373231df733b50df,0x9c19c0eb921df09c,0x3eb373ed737331c3,0xeded1eb1eb013ed2,0x1df20223af51b4e2,0xdf80e2631df5eb43,0x31df5b90dfeb2a31,0x21df020731df2028,0xeb02c21df0e20eba,0x8c021c077fed1c00,0xd0eb0eb331df0eb0,0x47551e72531dfede,0xf57d31df70763af5,0xdfeb7069c77e31d,0xf7041df7141df598,0xebb21df09c6f31d,0x56eb69cd21df709c,0x5671af677fed75f,0xeded0eb072af0eb,7]) (by decide +kernel)
def cap_d_9_3 : List EntM := decD cap_WS 256 9 [0x8180c201c0424ad,0x814180c1c0424ad,0x8180c201c0424a1,0x814180c1c0424a1,0x8180c201c049025,0x814180c1c049025,0x8180c1c049025,0x81418201c043825,0x818201c043825,0x814181c043825,0x8180c201c046025,0x814180c1c046025,0x8180c1c046025,0x814180c201c046425,0x8180c201c046425]
set_option maxHeartbeats 0 in
theorem cap_l_9_3 : LevelM cap_T cap_d_9_3 := capStep cap_l_8 (decHints cap_H 527 [0x2bd0b0e2ed1df823,0xd4e25a1df17a1df5,0xe20051df58087f8,0x2bd0b22fd1df8225,0xe27c1df28b3d1df5,0x1df5897f22a7f8d3,0x8b1125f41df20015,0x113c110e1df1132c,0x112128a1df51bd0b,0x1351df511216af12,0xf8222c8b2251120e,0xd1df52bd0b221e1d,0x51df20e12823c224,0x1451df5822751df6,0x24b0e25251df28d8,0xf38b9bf13230b1e3,0xb7f5c0e372f2979d,0xb0203225c1323323,0xf8b229bf267f24b0,0x255f2023d7f5c872,0xa30df2838b0e215c,0x3203303a51df13bd,0x9bf8b3cc1df135c2,0x72f8b18b4b8b2c2c,0xdf15c4b135c5c303,0x20201e25c5c4ba30,0x28b222c28b0e2f7f,0xaf022074f582022c,0x71df6c22361df527,0xf29af52828b87f22,0xb2c6c0e021e0461d,0x2c8b2c2c8b2c22c8,0xfbaf002002c8b2c,0xc2a0f0561df0a5fa,0xa0f0b61df2161df2,0xba7f2371df6c2a0f,0x961df2d61df5828,0x8b2c6c02c7f08f3e,0xc2c8b2c22c8b2c2c,0xfa0fe61df002c8b2,0xfa0f0a61df0200fa,0x28bc61df2861dfa0,0x2bb225c3223224b,0xc28b0e2124b0bf7f,0x71df5c8202241f22,0x28b5c2aaf24b220e,0xaf24b0b08f02200e,0xc822c28b241f0e25,0x2971df2020f71df5,0x8b97f28b2a71df5c,0x1df25ca90df6c282,0x2c7f0d51df0200b7,0xb2cdc1df26b5c24b,0x5c8b4b41f8b0e2c8,0x71df5c4b002c8b2c,0x4bc71df0081df5cd,0x1267f5c5c4b6c05c,0xff81df1e7f781df2,0xb118f113131650d,0x11b231ef2c140f4b,0x6df12c11881df40f,266132]) (by decide +kernel)
def cap_d_9_4 : List EntM := decD cap_WS 256 9 [0x814180c1c046425,0x8180c21081c0425,0x814180d081c0425,0x814180c20481c0425,0x8180c20481c0425,0x814180c481c0425,0x8180c9c201c0425,0x8141834201c0425,0x81834201c0425,0x81440180c201c0425,0x840180c201c0425,0x680814180c201c0425,0x5c0814180c201c0425,0x878180c201c0425,0x6808180c201c0425]
set_option maxHeartbeats 0 in
theorem cap_l_9_4 : LevelM cap_T cap_d_9_4 := capStep cap_l_8 (decHints cap_H 340 [0x1df01650df091df2,0x1df5af40f4b0b029,0x31ef2c2c9c1df248,0xf01981df40fdafb2,0x1df40f946dfb5fca,0xdf20888b82138258,0xdf3e1dfd70df6725,0xf11e30b04b0302e1,0xe82d70df88306a1d,0xdf8725df888b820,0xb04e1df205e1dfd7,0xe0dd1dfd70df84b0,0xdf191df808c1df80,0x5f2391df23bf8d70,0xe3161df38b313ecc,0x337c30b3ae1df7c1,0xdfc5f7c791df137c,0xaaf7af8b67f23390,0x3be1df7c8aff9f0,0x491df390df7c4b0b,0x1df691df27c591df,0xc3328b0e324b3289,0x30b31233ce1df531,0x1df58205e251320e,0xf52491df022020fe,0xf5bdbd0281e2e91d,0x55f220f91df21a1d,0x2002e7f202f7f002,0xdf81f2a1df1e00bf,0x30f2000a1df00f1,0x1df391df30f2081f,0x1f08d0e06b1df259,0xe91df227c49f81f8,0x61df11c5f1790df2,0xc0e1373f7c118b13,0xb11c1df11bb1137,0xb7c29f1df27c7c4b,0x1af1df1c12f91df4,0xe2180a1df2a91df8,0xbf561c208b0e2330,0x150b3a1df2022306,0x51df6af121990df2,0xdf8ba81df461dfa,0x3df1dfc5f9a1df47,0xf2c5f1990df6a1df,0xf0b04b3fc1dfac1d,216005]) (by decide +kernel)
def cap_d_9_5 : List EntM := decD cap_WS 256 9 [0x5c08180c201c0425,0x3c08180c201c0425,0x2c08180c201c0425,0x815240c201c0425,0x9240c201c0425,0x814100c201c0425,0x8100c201c0425,0x814180c9c1c0425,0x81418341c0425,0x818341c0425,0x81440180c1c0425,0x87814180c1c0425,0x680814180c1c0425,0x5c0814180c1c0425,0x3c0814180c1c0425]
set_option maxHeartbeats 0 in
theorem cap_l_9_5 : LevelM cap_T cap_d_9_5 := capStep cap_l_8 (decHints cap_H 490 [0x1df113e80df2e1df,0x1c118b1561df116a,0xf111c31ef1df7d11,0xd0b11b91df131d1d,0x12214b123227d4b7,0x21131ff1df50e18b,0x791df132a811ef13,0xe21210e2114b50b1,0xd238102df58288b1,0x891df691df225128,0x31ef250b4a1df202,0xf1431ef2b331efb3,0xe323e31e2311431e,0x1bb2321a1df2ec10,0xcec2b331ef0e3221,0x113329afec1e311e,0x38bb843311331ce3,0xf481c80ab88ab848,0x6bf461c830b8202d,0x88af8030b0af1df8,0x800b2a1df80c91df,0xe1df61c3ab88161c,0x1df10e310f0b0bb3,0xbbaf0ab3ab61c39a,0x3ce1df31c3ab1600,0x3ef1df11c30b0b1c,0xc9f0bd1df136330b,0x8b2324b22610b10b,0xb01c23202df5822,0x2ba1df2bb2324b3,0xdf5bdbd81e250bf2,0x208f0201b1df29b1,0xe02caf02971df220,0xf200402df81f95f1,0x8d0e02b1df03b1d,0x1df2eaf1bf81f81f,0xbd191df00f41df8b,0xe04b1df251df81f,0xb1df2e0b5f0e0c7f,0xe04af0502df81fb,0x90df81f81f07b1df,0x8b5af861df2c5f17,0x2df7c8d1dfa71df,0x790df0b016c1df0a,0x1df27c7c4beaf1bf,0xdf588b4e22c1df0c,0x203b1df201c20b02,0xf25c1df250bcb1df,0xf651df25d1df990d,0xdfb71df961df751d,0xc02dfc5f2bf8bb81,0x990df8c1df0470df,0xc5f0b04b1df1b1df,0xd1dfbc1df2c5f4b,0xf281e80df4e1df7c,0xc71dfa61df1c8c1d,0x2df7d1c1c8bc81df,0x4af2b1df01c1c1d0,0xfec1df87d4b7d0b0,0x24c1df13c1df2d1d,0x2df588b1e24b2212,0x26b1df28d20821e0,0x21c1df12214b50b0,0x3c22bb12]) (by decide +kernel)
def cap_d_9_6 : List EntM := decD cap_WS 256 9 [0x2c0814180c1c0425,0x3c08180c1c0425,0x2c08180c1c0425,0x815240c1c0425,0x814100c1c0425,0x814100c200425,0x8100c200425,0x814100c0425,0x81a20201c06a6,0x50180c201c0572,0x814180c1c0572,0x810180c200572,0x50180c201c0726,0x50180c481c0492,0x50180cd41c0492]
set_option maxHeartbeats 0 in
theorem cap_l_9_6 : LevelM cap_T cap_d_9_6 := capStep cap_l_8 (decHints cap_H 451 [0x828012df588b5e2,0xb1df2028b1df28d2,0x22c1df0c1df250bd,0xf0e1490df80f2812,0xdf2121fc1dfac1d,0x1df121252b61df49,0xcbd1df3c180f12d8,0x1011d1df11112df3,0x3c3c120180f180f5,0xdf01f280e23c211,0xdfbc1df26d1df5c9,0xc61dfc90df2820d1,0x2e81df22581df252,0xdf3ccd1df3c801f8,0x82d1dfec1df8212,0xf08d01fc90df3c52,0x23c3c52eb1dffb1d,0x431efd90dfec2832,0x235d1df111431ef1,0x122352d61dfd90df,0x51323dd1df33ec32,0xbbbbec129b1df8d3,0x81c0ab86d1df2131,0xd1df010f0b05e1df,0xbab1c02bf8dd1df7,0x1df8ab00be61df0a,0xb0b1c0abdafabd7,0xdf1c1c0b02df81c0,0x95f000bea1df0d02,0x1c1c000b00bbb1df,0x1df88d1dfad1df08,0xdf410f0b4bb0e4cd,0xab4d7f49f1df45f1,0xf44471df0b74f10f,0x10f4781dfab4e71d,0xe1df6e1df0b0b10f,0x4be1df3bfb02df48,0xf0bde1df10fe02df,0xb0f1dffe1df10f10,0x1df1f1df0b10f0b0,0xbf1df3f1df6bf42f,0x51df102df473f49f,0xf1c10f0b10fbbab0,0x7fdf1df351df6f1d,0x571df0ba5f10fabb,0xdf0b10fab881dfab,0xff1dfae1df6bf7e1,0xf0bee1df10f112df,0xdf002df4f1df0b10,0xf1c10f0b10fab151,0xfc02df451df902d,0x1dfab671df0bfaf1,0xab981dfab081dff7,0x10f10f0b302df10f,0xb10f0b502df402df,0xb02df702df602df0,0xfa02dff02df802df,0x2227adf212df012d,0xe2cc624df2664df,0xf9df4f9df664df,0xf664df279df664df,0x5b0e811ef51f28dd,0xf90f6b90f4bfc5b1,0x72f4d90f30b0e390,0x7f90f6be12df90f3,0x73bc2df90f334c36,0x6e12df90f372fd5f,0xf6b90f4bfc0e190f,0x9bf91adfb1190f90,0x4ddfadcb999df1fb,0xfb9bf91adfb11ad9,0xd94ddfadcb979df1,10]) (by decide +kernel)
def cap_d_9_7 : List EntM := decD cap_WS 256 9 [0x81984201c0492,0x81828201c0492,0x81834201c0492,0x3050180c201c0492,0x81418341c0492,0x8b0180c1c0492,0x814100c1c0492,0x810180c480492,0x8101828200492,0x8110c0c200492,0x814100c200492,0x814100c0492,0x50180c201c05ba,0x814180c1c05ba,0x810180c2005ba]
set_option maxHeartbeats 0 in
theorem cap_l_9_7 : LevelM cap_T cap_d_9_7 := capStep cap_l_8 (decHints cap_H 306 [0xe1f251f23b2e10df,0x25d72f282f229bf2,0x74df603b765de1f2,0x609bf60f6274df02,0xbcddf0e672f082f,0xe1f2e1f23b2e1f06,0x22072f282f229bf2,0x2cf0182f91900e1f,0x2f229bf26b202020,0x55f2d0f0022df007,0xf0f9bf138bcb3ad3,0xd122dfad372f7bad,0x3033ad1ad194ddfa,0xb3131b30b3d92df3,0x72fabbe9dfbe9df2,0xd30c338306134363,0x18bdf30c136a2dfa,0xdfad394ddf72fd5f,0xcb2df06606ad6122,0x2f082f606b2df676,0x606f12df06bcddf7,0x72f482f32b434343,0xb31d6435c4394ddf,0x2f4b69df32b43430,0x3b7f41d464343437,0x2df3af2df4030b40,0xab2bababd03df4e1,0xf0b811ef2b12b42b,0xdf14022df06f12d,0x4b4b1d7f416140a3,0x300fb119104bfc11,0x72f8b31323230b0e,0xc39b1d202222df03,0x72f0c31383f39c34,0x222df03]) (by decide +kernel)
def cap_d_9_8 : List EntM := decD cap_WS 256 9 [0x818201c0496,0x81018200496,0x818201c04608a,0x814181c04608a,0x81418201c048a,0x818201c048a,0x814181c048a,0x2240818201c06aa,0x3c081822101c043a,0x81b2820481c043a,0x81a2020481c043a,0x9e01820481c043a,0x8b01820481c043a,0x8141820481c043a,0x224081820481c043a]
set_option maxHeartbeats 0 in
theorem cap_l_9_8 : LevelM cap_T cap_d_9_8 := capStep cap_l_8 (decHints cap_H 195 [0xe0522df01fe06e3b,0x22df05fe0322dfa0,0x422dfa00822df07,0x1f5d1e202622df2e,0xf25d2282f1e26b25,0xe26b251f205d922d,0xf5db22df5d0282f2,0x2e25dd51df2a22d,0x32df5d020201e2,0x2df5d2d22df51f22,0x220206e3bf7f22e2,0xd51f200205d251f0,0xc22df5d251f005d5,0x5d51f005d5d51f2,0x200225d251f020e,0x20132df5d05d51f,0x8f2f22df5d5d51f0,0xe811efe811efc7f0,0xdf0286df1e040fdf,0x407df286df0e0186,0x286df286dfe89df0,0x20f9df466dfe89df,0xdf4ddca9f0df20e0,0x4d0276df24d2664,0xdfcb4dcba4df0fdc,0x61df22a4d4d8bc22,0xb4d0e89dfe811ef1,13]) (by decide +kernel)
def cap_d_9_9 : List EntM := decD cap_WS 256 9 [0x50081820481c043a,0x3c1820481c043a,0x501820481c043a,0x81418481c043a,0x3c0818481c043a,0x818232c1c043a,0x81820a41c043a,0x81820d41c043a,0x50081820d41c043a,0x501820d41c043a,0x81b30201c043a,0x81b34201c043a,0x818d0201c043a,0x81900201c043a,0x5008189c201c043a]
set_option maxHeartbeats 0 in
theorem cap_l_9_9 : LevelM cap_T cap_d_9_9 := capStep cap_l_8 (decHints cap_H 249 [0x3e2f1fdbdb4dcbfb,0xbcb6c0cbf0e25588,0xcb8c01ecbfbcbfb6,0xd22df6c0db2cbcb0,0xc01e4d8b4d2b4d4d,0xb2cbcb0242dfcba8,0xedddbdddbdb7afd,0xcdbdbe32df8142df,0x7bccdc40fdfdcdcc,0xd6c00ea01edc7bdc,0x6dfdc3b6cdd6c3b4,0xea01ea7ba7b6ba66,0x32df00a4d932df00,0x3b232df432dfdd83,0x1ecb7bcb7b6bcbdc,0xcb00cb4df0f0cba0,0xdbdb00ecbfbcbdd5,0xfbcbfb6bcb6c091f,0xb5cbcb0cb8c01ecb,0xc7bdc7b6b2edc3bd,0xca0e1bdfdce5bdfd,0x6c026c3b4de5bdf6,0xe27b27b1e20e3b6c,0xc3b02dc20dd20200,0xb6bdda40dfe5bdfd,0xa0ddddb40df7bdd7,0x2b32df24da342df,0xba40df632dfa32df,0x1ea7ba7b6b0eadc3,0xb8c0dda088cfdadd,0x5632dfd4bdffdfbf,0x91f2a40df]) (by decide +kernel)
def cap_d_9_10 : List EntM := decD cap_WS 256 9 [0x50189c201c043a,0x3c09e018201c043a,0x3c081018201c043a,0x8144018201c043a,0x84018201c043a,0x8b018201c043a,0x5c081418201c043a,0x87818201c043a,0x3380818201c043a,0x18c0818201c043a,0x300818201c043a,0x2c0818201c043a,0x3c5c18201c043a,0x505c18201c043a,0x503c18201c043a]
set_option maxHeartbeats 0 in
theorem cap_l_9_10 : LevelM cap_T cap_d_9_10 := capStep cap_l_8 (decHints cap_H 239 [0xf1f0f1f1e05efb00,0x2002276df5732df0,0x1f0c270f322df78f,0xe22df36f20a850ab,0xe24d542dfcb8bcb,0xb6b1ecbdc3b361df,0x24dcba0cbcb7bcb7,0x3bcbcbf0f0dd20cb,0xf7bf0f7b3ef0fdc,0xb0ecba0642dfcbaf,0xc1ecbe32df58bcb8,0x32df80a08b0e0fcf,0x3b561df2f40df823,0x9c7b9c7b1e9c23b2,0xf921df22dd029c20,0x7b07b3e00e3b40fd,0xb3e23b0e02dca2e0,0x252f52f052527b27,0xb4e03b03b04f0df2,0xbd8fa02aa2e07b07,0x20857b27b3e23b23,0xe80a5e833f25db0e,0xf8f80808a432dfa0,0x232df3e0fb0fb5e0,0xea1f53e091f0085,0xa505a1ffba1ffb6b,0xf550055f1f50db55,21]) (by decide +kernel)
def cap_d_9_11 : List EntM := decD cap_WS 256 9 [0x305018201c043a,0x2c5018201c043a,0x81410201c043a,0x814189c1c043a,0x81440181c043a,0x87814181c043a,0x5c0814181c043a,0x3c0814181c043a,0x2c0814181c043a,0x814101c043a,0x810182048043a,0x810189c20043a,0x878101820043a,0x5c08101820043a,0x3c08101820043a]
set_option maxHeartbeats 0 in
theorem cap_l_9_11 : LevelM cap_T cap_d_9_11 := capStep cap_l_8 (decHints cap_H 306 [0x2dfdb2e0fb0fb8e0,0x6b2e505063fdb553,0xf5db0e50db5fb5fb,0xb2b0eab2bab3e023,0x1f00742df41e02ea,0xbaf80e08a0e0a04b,0xf002e8b2b8b8b220,0x2df200e20220742d,0xbcbf22df6c0202b3,0x2df0ecb8bcb2b6bc,0xbcb08c0842dfcb04,0x202861dfc32df2c,0x208bf0028b22b2e2,0xe0a21df0e2f32df0,0x3e0a42df008b02b7,0xe202a61df2d32df8,0x208b42df588b22b3,0x61df22022dd0e205,0xb22b3e2020286f2b,0x2df25208d42df588,0xb9e022f2c61df2c3,0xbab2b0eab2b2baba,0xbf0e0ab2babab2ba,0x42df2e0a42df0e08,0xcd5fa6c0e61df80,0xdfcba02ed5f0cd5f,0xdf5242dfcbaa0642,0xdf045e0c0e0cb142,0x9c0e09cb1f1e0742,0xc0c1e9c3e05342df,0x2df0e08bf049c0c9,0x522df00b21df5544,0xa42df0a0c00c5e0,0x22df4e0b1f0e05aa,0xc70f0c6b1e70f504,0x5142df5b42df540,0x5f550a5]) (by decide +kernel)
def cap_d_9_12 : List EntM := decD cap_WS 256 9 [0x3008101820043a,0x8141020043a,0x81410043a,0x3c08180c201c049a,0x3c0810180c20049a,0x5c08180c20049a,0x3008180c20049a,0x814100c20049a,0x814100c049a,0x814180c1c05da,0x8180c201c073e,0x8180c20481c0462,0x814180c481c0462,0x8180c481c0462,0x81834201c0462]
set_option maxHeartbeats 0 in
theorem cap_l_9_12 : LevelM cap_T cap_d_9_12 := capStep cap_l_8 (decHints cap_H 303 [0xa0c00c7e0622df00,0x4fa0e05aa0c42df0,0xdf00722df06c400f,0xab2b2bab46c04032,0xb2babab2b4ab2b0e,0xdf4242dfa8bf400a,0x4f4542dfa0400b42,0x32df00822df0a5f7,0x2babab2bab6c06c1,0x2df08bf0ab2babab,0xffafd42df842dfc4,0x4df219322df61f70,0x422df61f06fa0c36,0xaf42df0c364df51a,0x15b9b522df003dbf,0x364df70c0041f0e0,0x10622df00100a0,0xf0a364df70c0041f,0x400304cfa00a152d,0x400b722df005d2df,0x62b41f0eab2baba1,0x2dfa1e0abab364df,0x571df471dfa0e0f4,0x1c0e00b0822df0e0,0x1f2bababe03df0e0,0x2bab364dfab2b2b4,0x152df9e0ab2babab,0x3671df052dfe42df,0x90f116b90f4b0b11,0x79b5af90f6b252df,0xb37bcc3b4b4b90f3,0x90f0ef0f4b4b90f5,0x8b2c22df4d38b30e,0x2f8b2d22df8b382f,0x8baaf352df852df8,0x2b4d923922df8b4d,0x4d4d41f4d18bdf4d,0x1e20adad94ddfad,0x2f1e2d0f2023b3b2,0x2dcbdf0fcbdf1e28,0x352df252f]) (by decide +kernel)
def cap_d_9_13 : List EntM := decD cap_WS 256 9 [0x840180c201c0462,0x5c08180c201c0462,0x81418341c0462,0x81440180c1c0462,0x840180c1c0462,0x5c0814180c1c0462,0x814100c1c0462,0x814100c200462,0x814100c0462,0x8180c201c05e6,0x814180c1c05e6,0x810180c2005e6,0x81828201c0466,0x8141834201c0466,0x81834201c0466]
set_option maxHeartbeats 0 in
theorem cap_l_9_13 : LevelM cap_T cap_d_9_13 := capStep cap_l_8 (decHints cap_H 299 [0x82f28b5be22dfad1,0x9009b4b4da52df8b,0x220452df8b82f71,0x282f4e26b2025d,0x71df2552df0c52df,0xf82f8b28b1f22df9,0xdfa71df552dfd52d,0x692df28bcb8b1a22,0xbdfcb2bad41fcbcb,0xe52dfad752dfcb18,0x2f21801adad94ddf,0x1df652dff52df8b8,0xe0e92df1b4030c7,0xf0eab2bab811b00b,0xe0ab82fab2bab41,0x8752df0e0f52df04,0xf04bb445c34d71df,0xab42b441400b032d,0x404d0cdf42b441f4,0xbdf952df4852df40,0xf4a52df0dcbdf4dc,0x132df0b22df0e71d,0x2df6baf2df4000b4,0x1f2bababf03df425,0x82fab2b2bab2bab4,0xdf00b52df0ab2bab,0xf062df0406c04c52,0xff71df4e52dfd52d,0x3b3b29c7b79b081d,0x41f9c9c725b37bcc,0x4b0b0024b3020e9c,0xe241f0e2124b2,0xc0e09c1d202162df,0x9c9c5183f0c9c0c4,0x162df049c79c41f,0x3b60f6f92df76b0e,0xaddf060f0094f3e0,0x62df94f2d0f26b07,0x92f292fe1f00e7f4,0x6df0e094f021e03b,148]) (by decide +kernel)
def cap_d_9_14 : List EntM := decD cap_WS 256 9 [0x81418341c0466,0x91414180c1c0466,0x87814180c1c0466,0x2c0814180c1c0466,0x814100c1c0466,0x8101828200466,0x93010180c200466,0x87810180c200466,0x300810180c200466,0x814100c200466,0x814100c0466,0x50180c201c0576,0x814180c1c0576,0x810180c200576,0x50180c201c058a]
set_option maxHeartbeats 0 in
theorem cap_l_9_14 : LevelM cap_T cap_d_9_14 := capStep cap_l_8 (decHints cap_H 232 [0xf02092f292f6b3e0,0xf0946df662df0094,0x2f862df94f1b5fca,0xf2161f47f481df09,0x4fc21df10962df94,0x1a2f581df0b62df9,0x1b10b10a2df1b103,0x10194f12bab2b181,0xf1946df0011962df,0xdf76b2e0fa2df6da,0xf0362df94f0e07b2,0x1262df07addf562d,0x512df06b762df94f,0xf10962df94f7161f,0xfa62dfb07df1d21d,0x1e12df31f3f0262d,0x2b141610b16d2df4,0x62df16c194f12bab,0x6df462df362df119,0xb01881df781df194,0x1bf2df762df010b6,0xb703df862df252df,0xb0e2bab2bab2baba,0x62df00562df094fa,0x62df0946df6c16c6,0x1dfb62df1a62df19,0xadf19104bfc2e198,0x12104b0b1130e097,0x1df00c62df01100e,0x9b0c7104b4c113c8,0xc62df011097adf,0xbf916b4bfc114b11,0x10e6b19]) (by decide +kernel)
def cap_d_9_15 : List EntM := decD cap_WS 256 9 [0x814180c1c058a,0x810180c20058a,0x8180c9c201c05c6,0x50180c9c201c05c6,0x8180c201c05b2,0x50180c201c05b2,0x810180c2005b2,0x8180c201c054a,0x50180c201c054a,0x814180c1c054a,0x50180c21bc1c06,0x814180dbc1c06,0x8180c22141c06,0x814180e141c06,0x50180c214c1c06]
set_option maxHeartbeats 0 in
theorem cap_l_9_15 : LevelM cap_T cap_d_9_15 := capStep cap_l_8 (decHints cap_H 272 [0x9bf1124b24b0b113,0xf216b2d62df6b112,0x716b4b4c111dd81d,0x1d62df6b416b110c,0x2f94ffb7361f6b6b,0xacf1f94f5161fac5,0xb17bcc3b3b02379b,0x1010e09041f00797,0xf0e09fb04bfc0e05,0xc4c0e053009041,0xa07041f0e00c70c,0x3b227b79b00e62df,0x241f1e27b17bcc3b,0x6b54b516bdb26b2,0x1f6b559fb6b4bfc0,0xb00223db6b6b96b4,0xe241f0e2124b24b0,0x62df6b2072df6b80,0x4b1fbfc11e81df2f,0x14bf1f4bf1ffc0e1,0x92df4b38b0b334b9,0x4b213eb34b30b33d,0xb777b729c9b9c9c2,0x74b4b75b37bcc3b3,0xdf4b1b20b22c12df,0xb8b4b4b0b0022e92,0xc112d12df24b221e,0xf4bf1ffc1e10110f,594065]) (by decide +kernel)
def cap_d_9_16 : List EntM := decD cap_WS 256 9 [0x814180d4c1c06,0x8180c22ac1c06,0x50180c22ac1c06,0x8182820481c06,0x814183420481c06,0x8183420481c06,0x3050180c20481c06,0x2c50180c20481c06,0x2c180c20481c06,0x8141834481c06,0x90c180c481c06,0x87814180c481c06,0x2c0814180c481c06,0x3c14180c481c06,0x2c14180c481c06]
set_option maxHeartbeats 0 in
theorem cap_l_9_16 : LevelM cap_T cap_d_9_16 := capStep cap_l_8 (decHints cap_H 191 [0xe10a2df01b100b11,0x91df00112104b0b0,0xb3b773070609b002,0x12df70077b77bcc3,0xffc0e0512e0fc00a,0xdfdb09fb0f1f4bf1,0x61b2df676a606b12,0xdf670df6631f3b0e,0x70df60f6670df082,0xe1f391df222a2df6,0xf60fe1fc22dfe1f2,0xec0fe1fbd3bc0f60,0x172df0c0f8dd0f20,0x55112b3f272dfd1f,0xdfd22df26b12f0e2,0xf672df782df0352,0xf0bd0472df5a2dfc,0x1df572df2c0f8dc0,0xad30e4d2b591df49,0xde64df94ddf6a2df,0x372dfe64df8b8b3a,0xff14df612ade64df,0xa2df0af772df472d,0x691df872df572df8,0x12539a2df5332c3f,0x8238f1791df225b2,0x91df0e251aa2df58,93992]) (by decide +kernel)
def cap_d_9_17 : List EntM := decD cap_WS 256 9 [0x2c08180c481c06,0x503c180c481c06,0x2c50180c481c06,0x814100c481c06,0x50180c20a41c06,0x814180ca41c06,0x3c180ca41c06,0x3050180c20d41c06,0x2c50180c20d41c06,0x2c180c20d41c06,0x2c08180cd41c06,0x503c180cd41c06,0x2c50180cd41c06,0x50180c20cc1c06,0x3050180c20cc1c06]
set_option maxHeartbeats 0 in
theorem cap_l_9_17 : LevelM cap_T cap_d_9_17 := capStep cap_l_8 (decHints cap_H 175 [0xac1db99ac1acdbdb,0xac1acdbdb9391ac3,0xd2df33033a2b3639,0xdf61b30b31363638,0x32df1fb18af83672,0x9119d4bfc19d0e12,0x3b72df919d666df0,0xd0e3452df332df2b,0x1339d30b33ca2df9,0xf189d666dfa72df0,0xe3b91dfa91dfb72d,0xe31183d8432dfec1,0x3d892df3e3ba2df3,0xf076f1b72df1e1ec,0x526fd72df3cfc72d,0xc1acdbdbc4f2e511,0x391ac3ac1db9911a,0xf1fb19ac1acdbdb9,0x9d4bfc19d0e1532d,0x2df919d666df0911,0x25fe72df0e90f7]) (by decide +kernel)
def cap_d_9_18 : List EntM := decD cap_WS 256 9 [0x8180e18201c06,0x50180d20201c06,0x8180eb0201c06,0x50180eb0201c06,0x50180cd0201c06,0x50180d00201c06,0x50180e98201c06,0x50180f40201c06,0x818349c201c06,0x818a89c201c06,0x90c1984201c06,0x81984201c06,0x819dc28201c06,0x3c08101828201c06,0x8781828201c06]
set_option maxHeartbeats 0 in
theorem cap_l_9_18 : LevelM cap_T cap_d_9_18 := capStep cap_l_8 (decHints cap_H 273 [0x1f9c79b09c7b9c9c,0xb37bcc3b3b261f26,0x51161fa1ffb11025,0xb229154bfc11592f,0x2db292f579b61f27,0xb6b527b17bcc3b3b,0xdb592f55161f5fb6,0xffb5b9fb54bfc005,0x15b721f15bac632d,0x91f4bf1ffc5b121f,0x118cfb11e5bdf21f,0x4bf1ffc118c0e18c,0xc732dffb1918c91f,0xfc1121f0e121f11a,0xe5bdf21ff1f4bf1f,0x18c0e18c118cfb11,0xf918cf1f4bf1ffc1,0x23b60f220200e261,0x27202d0f252f052f,0xf752f052f73b2727,0xf2b2df5d02e20760,0xdf372df5d4e2e10d,0xdf2d0f5d274df274,0x20251f0e3b0e2e10,0xde10df3b3b2e10df,0x51f0e3b0e10df5d5,0x5d51f1e3b2e1f5d2,0x7adf0e03bbcddf5d,0xdf3b3b31f074c3b2,0xf60f04cbcddf0279,0x6982df706b1f031,0xe767700324dfe6f7,0xf21df7760f000]) (by decide +kernel)
def cap_d_9_19 : List EntM := decD cap_WS 256 9 [0x3c081828201c06,0x15c081828201c06,0x30081828201c06,0x8141028201c06,0x814401834201c06,0x8401834201c06,0x5c08141834201c06,0x8781834201c06,0x5c081834201c06,0x3c081834201c06,0x1b4081834201c06,0x2c081834201c06,0x8141034201c06,0x81418a8201c06,0x87818a8201c06]
set_option maxHeartbeats 0 in
theorem cap_l_9_19 : LevelM cap_T cap_d_9_19 := capStep cap_l_8 (decHints cap_H 285 [0xdf870df06b322df,0xddf70ab2df60f687,0x31f3b2d60f664fbc,0xf3b59f60f64f064f,0x3be811ef007add,0x11ef13f13f74c31f,0x3b40fdf31f62d0e8,0x7007004c0407df3b,0x77b1f0d4bdf7076,0xdf70766b82df067,0xb066274df00660bd,0x6b1f06609d2df61,0x2df61bd24df66066,0xfc9fc91df6006098,0xfe91df0e2c0f2c2d,0xf60f2d0fe22dfd0,0xc0f60f03c2dfc0f6,0xf20d0f2e1fc0f52f,0xc0fc0f08dbd3bd0,0xf82a72df804c2df,0x200e261f0a1df26,0x1df22d0f0472df22,0xb02e1f84e020e003,0x1e20850e292f1e03,0x2252f52f0523bd0f,0x11ef20946df3b69f,0x8d03be811ef1e0e8,0x6df3b3b40fdf2e1f,0xe20850e292f0e014,0xe04048f25572df1,0xe0ad2df41e0fcbdf,0xf004c2df04dcbdf1,0x60f1e08672df00e1,0x2df06202e22a1df8,0x3b2772df0220707c,0x23a1df2260f023b2,0x31df7760f0272772,1]) (by decide +kernel)
def cap_d_9_20 : List EntM := decD cap_WS 256 9 [0x818a8201c06,0x81880201c06,0x5c081880201c06,0x50081880201c06,0x30081880201c06,0x501880201c06,0x30501880201c06,0x8141870201c06,0x81870201c06,0x3c081870201c06,0x50081870201c06,0x2c081870201c06,0x501870201c06,0x2c501870201c06,0x8f4180c201c05]
set_option maxHeartbeats 0 in
theorem cap_l_9_20 : LevelM cap_T cap_d_9_20 := capStep cap_l_8 (decHints cap_H 293 [0x3b7620200e3b2270,0xb260263b3b700707,0xe00e3b0671e01e3,0x63b3b7007073b769,0x671e0901e3b9600,0x90070973b7690977,0x969172df07090090,0x670e091f9093b90,0x97e07cf797690977,0xe09c72df2e095e0,0xe72df9091e090e09,0xc2df00202e25cf99,0x23b2872df022020a,0x204a1df22d0f023b,0x3b3b2020200e3b0e,0xb2d0f0203b3b91e0,0x90e20950e20901e3,0x1df2252f52f0923b,0x2df0909002090090,0x1f9093b902d0f927,0x58f2990e20950e29,0xd72df2e095e097e0,0x955909596b590e09,0x32df5a0df1e146f9,0x3c152f6e1552f558,0x2f52e1992df3c7e1,0xe1482df13c3e13c5,0]) (by decide +kernel)
def cap_d_9_21 : List EntM := decD cap_WS 256 9 [0xaa0180c201c06,0xb44180c201c06,0xb48180c201c06,0xb4c180c201c06,0xa1c180c201c06,0x930180c201c06,0x2c40180c201c06,0x8b8b0180c201c06,0x3cb0180c201c06,0x858180c201c06,0x914180c201c06,0xa9c180c201c06,0x8b8180c201c06,0x16408180c201c06,0xd808180c201c06]
set_option maxHeartbeats 0 in
theorem cap_l_9_21 : LevelM cap_T cap_d_9_21 := capStep cap_l_8 (decHints cap_H 288 [0xbc2df90f37b0ef0f,0xf4b90f3390f339b,0xb90f5b90f5bcc3b9,0xb239b9c7b0e9c4b4,0xe015b0cc3b23b37,0xcc3b03b13079b07b,0xb279b6b7b0e217b0,0xb274dfcc3b23b117,0xb83f37b9c9c317b6,0x5b4bcc3b783f37b4,0x17117b001812df77,0xf777b0cc3b73b730,0xabdf5fabdf12612d,0x3688f252112f1f1d,0x3355fcf8c282df8c,0x5151553533ec2df5,0x7b6b9d932df317f1,0x66df39b0d2df9d33,0x92df134b9d339d36,0xd1cc3b182df3b9d8,0xf312df01382df5b9,0x79b561f7b221412d,0x17b5cc3b23b1292f,0xf5b7b6ba32df85f2,0xcc3b0e321f339b21,0xb21f5b21f5be5bdf,0x38c37337b6ba34b4,0xf775b8ccc3b73b0e,0x239079b007b0e0ec,0x17b9cc3b93b0ebdf,0x79b950f7b0e2e9f9,0x3b284df27b27b922,0x221df217b9cc3b2]) (by decide +kernel)
def cap_d_9_22 : List EntM := decD cap_WS 256 9 [0x2b408180c201c06,0x1c008180c201c06,0x5150180c201c06,0x2c5c180c201c06,0xec180c201c06,0x303c180c201c06,0x518c180c201c06,0x2b450180c201c06,0x1c050180c201c06,0x2c30180c201c06,0x8110c0c201c06,0x8b0100c201c06,0x814180d201c06,0x814180cd01c06,0x814180d001c06]
set_option maxHeartbeats 0 in
theorem cap_l_9_22 : LevelM cap_T cap_d_9_22 := capStep cap_l_8 (decHints cap_H 317 [0xb11279b150f7b212,0xc3b23b284df17b17,0x17b229cf29274dfc,0x1f02f79cc3b73b27,0x150f0e150f6bfb1a,0x4b284dffc1131fb1,0x8165f1934b39f1f1,0xb72df11819b00f11,0xe01e3ebf99b19b99,0x1003303e303e3112,0xf11611a137f101e,0x2f9d3f1313993130,0x1f14bfc1551fb15c,0x6b6b529f1934b39f,0xb919150f91950ffb,0x19f9fc090284df9f,0x5f9fc0900e5fb6b5,0x9100fe0fe0fdbdbe,0xf901e9f72df9100f,0xbab2b2b32c0df98c,0xdf134b1f39b60e3a,0x274df0330b5c394d,0x274df9b9b3274df6,0x6b1f39b60e3aa363,0x2df6ec130b7c3313,0x222b17c5b9b39b08,0x10b161f6d2df5113,0x292f1124b4b5b24b,0x2df2b318f25b592f,0x337d2df21f0e31b3,0xbdf682df2321f30b,0xc2b33ba1df221fe5,0x30b0e38d2df8c338,0xf88c782df13eb38c,249]) (by decide +kernel)
def cap_d_9_23 : List EntM := decD cap_WS 256 9 [0x81418349c1c06,0x81410281c06,0x8144018341c06,0x8781418341c06,0x5c081418341c06,0x3c081418341c06,0x1b4081418341c06,0x2c081418341c06,0x81410341c06,0x8781418a81c06,0x81418a81c06,0x81418701c06,0x2c081418701c06,0x8781440180c1c06,0x2c081440180c1c06]
set_option maxHeartbeats 0 in
theorem cap_l_9_23 : LevelM cap_T cap_d_9_23 := capStep cap_l_8 (decHints cap_H 260 [0x20ad2df0061f0e2,0xf02682df200e2022,0xf1b2e01b000bf260,0xdf1b0e01b3e0e64d,0xb4e00e2df1b00fd2,0xdf882dfb82df1b01,0x26bf22dfea1dfa82,0x2dfc0f192df552df,0xbd0c82df092df06e,0xfd82df2c0fc0f08d,0x42f002261f2eaf1b,0xf22f82dfc82df020,0xe020e0331df23b1d,0x2e82df86e08e2df0,0x582292f24af2b1df,0xf0e205202089e2df,0x7f26b1df22022d0,0xe811ef20946df0,0xf0040fdf0e0ae2df,0xdf8d2bd8d0e0146d,0xce2df582292f27b1,0x8b1df2d82df25208,0xf0e042f02fe0b2f2,0x95f8192df7e08e2d,0xde2df01b0e2bb1df,0x31df0e2392df0220,0xf3e0200e20200204,0x2df2e023e020ee2d,0xe2020020cb1df229,0x3e0201f2df3e0200,0xfdb1df2492df2e02,0x82f2df580e2eb1d,0x2fb1df2592df2522,0x2dff14dfdf2dffbf,0xf2df531df292dfc8,0xc1df492dfd82dff,1343]) (by decide +kernel)
def cap_d_9_24 : List EntM := decD cap_WS 256 9 [0x3c1440180c1c06,0x2c1440180c1c06,0x2c0840180c1c06,0x814dc180c1c06,0x3c08b0180c1c06,0x91414180c1c06,0x878b414180c1c06,0x8b414180c1c06,0x94414180c1c06,0x1500814180c1c06,0xd80814180c1c06,0x2c5c0814180c1c06,0x18c0814180c1c06,0x1c00814180c1c06,0x3c5c14180c1c06]
set_option maxHeartbeats 0 in
theorem cap_l_9_24 : LevelM cap_T cap_d_9_24 := capStep cap_l_8 (decHints cap_H 270 [0x5b215211003df512,0xdf58245f11c1df22,0xf22c1df252218103,0xfac1f62dfc32dfe4,0xdfacac592df1203d,0xdf9d1652df2b1d32,0xdfe82df0b0e13303,0xf1800e19d9d4b666,0xdf4c1df3c1df792d,0xc3403dfac11ace32,0x2ac1ac5bac1ac5ba,0x2361f703df582b0e,0x21150b02092f292f,0x3dfb41df29c1df2,0x32df631df2392df8,0x13903df21f112b1f,0x4be5bdf0b1f82df1,0xc15c1df22121f21f,0x11a03df8c1b12b18,0xb18c8c4b0b1092df,0xf12b1126c1df118e,0x284df2131d03df50,0xdf222e124b50f0b1,0xf82b0e2721df1cc1,0x284df2238f03df50,0x92df224b50f0b020,0x9f2dc1df228b28b6,0x21101a07df013dfd,0xf51b2b12d4fec1df,0x4b214b50b121313d,0x51b2b2239f1224b1,0xf2250b02022613df,0x31713df00f1181a3,0xf801181e18100f81,0x44f11d1d]) (by decide +kernel)
def cap_d_9_25 : List EntM := decD cap_WS 256 9 [0x2c5c14180c1c06,0x81440100c1c06,0x3c0814100c1c06,0x300814100c1c06,0x2c0814100c1c06,0x810180c21bc06,0x810180c214c06,0x878180c20f006,0x3008180c20f006,0x814100c20f006,0x814100cf006,0x8101828204806,0x3c10180c204806,0x8b0100c204806,0x814100c204806]
set_option maxHeartbeats 0 in
theorem cap_l_9_25 : LevelM cap_T cap_d_9_25 := capStep cap_l_8 (decHints cap_H 368 [0xe838813df00f1e8,0xdf8081792df1800f,0x1042dfcb1c8f82d1,0x1b01311f1752df2b,0xdf11df2df1a03df1,0x811b1192df0b1882,0x80f12b18418d1df1,0x41b013713df0e141,0x610b18982df313df,0x4f1bd1df88111b11,0xb1b01b02b0e01b05,0xb00b82df1b01b001,0x2dfa89df11b00b01,0x1bad1df1bb92dfc9,0x8848cd82b884835f,0x41b083813df013df,0xb0808a82df613df,0xdf8181b080c92df8,0xd0c0c9b1d68f8cd1,0xe383fb1f334c39b1,0x73d92df4b37383f0,0xf4b74c173009b14b,0xdf019b0c74b0e7b1,0xdf5b0f92df7010a2,0x3726df31c0360064,0xf610725df6f14df0,0xef00e16d0116011a,0x2f60725df611a811,0xdf1330b340032b3e,0x725df61363032d2,0x37e1df6e1df133,0x30100e64df61e02b,0x3df113df01030b00,0xef6160010e060091,0x68e1df1a2df1a811,0xdf670df6631f6a60,0x70df68b2df766eb2,0x70df3a2df64a2df6,0x2df536ec2df53566,0x3a37bf399f15639a,0x3ac36137cac363ec,0x3ec3630b3a28f32b,0x432a2df69a2df136,0xae1df3bf]) (by decide +kernel)
def cap_d_9_26 : List EntM := decD cap_WS 256 9 [0x3c0810180c4806,0x814100c4806,0x810180c20a406,0x810180c20cc06,0x810180e182006,0x810180d202006,0x810180cd02006,0x810180d002006,0x81018289c2006,0x814100c9c2006,0x81019dc282006,0x8781018282006,0x5c081018282006,0x3c081018282006,0x15c081018282006]
set_option maxHeartbeats 0 in
theorem cap_l_9_26 : LevelM cap_T cap_d_9_26 := capStep cap_l_8 (decHints cap_H 348 [0xdf403dfac11142df,0x8fe12df31acac3a2,0x28f242dff70df2b2,0x328f128f852df6a,0xdf2dc03df6030bec,0xec5a2dff70df64a2,0xa2df16167a2dfec1,0xa30c3be1dfaa2df8,0x33730d2df9d334c3,0xa2df9d3666df9b9b,0x30c39d6ba2df137c,0x3730d2df9d334c3a,0xea2df9d3666df013,0xc9c9c9d6da2df137,0x1f05d2df0461f9c0,0x5170c9c0c4c0e06,0x2df5492f70f0c110,0xc7154b4c1161f6d,0x1342df0c35fa2df1,0x4c337d2df21f39b3,0xe5bdf0b2df7321f3,0xf8c39b3aa0c3721f,0x37b1f334c0e38d2d,0xc1b2df731f9b370e,0x2df06324df0705b8,0x700e7b1f0770769d,0x342b32b37070b2df,0x30b3431bf24df334,0x4643ebb1f39beb0e,0xbcddfce1df49b39b,0x2df02d279df060e0,0xdf74c04cbcddf0cd,0x324df031f031f4b2,0x2df7076fd2df0670,0xdf06707002af775b,0xb1f70070766760e2,0x22df13f7700e7077,0x4ffb2dfbcddf06b4,0xf02d3a2df61e2df6,0xf9b2df664f064f31,0xddf089facf70bb2d,0x2df02de811ef007a,0xf0040fdf31f62d2e,0xc13f004c04c0407d,0x13f13f74]) (by decide +kernel)
def cap_d_9_27 : List EntM := decD cap_WS 256 9 [0x30081018282006,0x5c0818282006,0x300818282006,0x81410282006,0x81410342006,0x8781018a82006,0x81018a82006,0x81018802006,0x30081018802006,0x3008e4180c2006,0xa1c10180c2006,0x93010180c2006,0x878b410180c2006,0x8b410180c2006,0xa0410180c2006]
set_option maxHeartbeats 0 in
theorem cap_l_9_27 : LevelM cap_T cap_d_9_27 := capStep cap_l_8 (decHints cap_H 340 [0x66763e2df0670700,0x522df00632f70707,0x631f6760f060f0e0,0x6ab2df60f64bf4bf,0x4bf013f7031f0e07,0x622df00613f704bf,0x631f67a0262df0e0,0x5e2df4bf1c2df4bf,0xe076bb2df9b2df6,0x3f24f4bf4bf013f,0x722df0e0f12df6,0xd060362df0952df6,0xf6fd2df606cd2df2,0xf01e2dffb2df4a2d,0xdf606002d02d3b2d,0x1df0c2dfdb2df1c2,0x4022df4ee1dfde,0xf4dcbdf4404032df,0x2f40010f4004462d,0xe2df45a2df2a2df4,0x400b0f003b2df09,0x43c2df2c2df5c2df,0xf047000f1dffe1df,0xf776c2df0776de2d,0xf06060074e06d31d,0xe05676ee2df07c2d,0x60074e0673e074c0,0x76fe2df09c2df060,0x73e074c0e08c2df6,0x70e60f2df0670e0,0x7df10f2f707013f7,0x1a07df18f2df01a0,0x9c14fa6f0e0a07df,0x7733af2df4b40c0e,0x12df7714b4c0783f,0x731bf2df060c0e09,0xc104c0707b2df70,0xc2df803df712df77,0x10c1442dfe31df76,0xb2df113903df21f1,0x1f21f4be5bdf4c15,0xbcddf0c1061f7712,0x4b4c1011b03df04,0x841df0e16710]) (by decide +kernel)
def cap_d_9_28 : List EntM := decD cap_WS 256 9 [0x8b810180c2006,0x1500810180c2006,0x1640810180c2006,0xec0810180c2006,0x303c0810180c2006,0x18c0810180c2006,0x1c00810180c2006,0x3c5c10180c2006,0xec10180c2006,0x303c10180c2006,0x8110c0c2006,0x814107c0c2006,0x81410e40c2006,0x81440100c2006,0x8b0100c2006]
set_option maxHeartbeats 0 in
theorem cap_l_9_28 : LevelM cap_T cap_d_9_28 := capStep cap_l_8 (decHints cap_H 396 [0x33c03df8c60c6baa,0x4c0708b2df731f67,0x1170f741df77118c,0xc1313d03df50f40c,0xf4c1284df6b2df10,0x821df171650f4b50,0x53ae03df0a0c0e0,0xc00c04c0e00ebdf,0xc1010521dfa70c00,0x10101313113df010,0xf27f1716104b014c,0xf8c2df9b2df1213d,0x56cf611df711a07d,0x54c173313df540c1,0xdf774b0e7b1f74b,0x71613df540c6b57f,0xf1aaf5f754c070,0x5bfba2df133713df,0xb116100f61ab2df6,0x30164e03dcf19b19,0x63913df02d2df030,0x1df610010161e013,0xa13df00f6aa57f12,0xbb2df62dda2df631,0x11dfccf0611600f6,0x2babab2b2b309f6a,0x4ddf432b12bab2b4,0xa2df3430b5c0b439,0x6cb2df042b2df046,0xe0614149b0720df1,0xf1c040e031e042b1,0x3b2df004f2df7a2d,0x2df011e0725df00b,0xdc2df1c463d2df1d,0x2f1df1f1dfcc2df1,0x3df14013012b1001,0x16141000b0e101b0,0x2dfcb14f1df3f1df,0xf111f1a52df2b154,0xf141bb147c13df2d,0xf11f0b1db2df003d,0xdf141613c2df2c2d,0xf122df373f49fdab,0xa7bf642dfb80df7b,0x363ec37bf17bfac6,0xfec2df130b7c0b7c,0xecac6eb2df2d403d,0x7cac16169bacec1]) (by decide +kernel)
def cap_d_9_29 : List EntM := decD cap_WS 256 9 [0x87814100c2006,0x5c0814100c2006,0x3c0814100c2006,0x300814100c2006,0x2c0814100c2006,0x814100c9c06,0x814102806,0x814103406,0x814107c0c06,0x81410e40c06,0x81440100c06,0x87814100c06,0x5c0814100c06,0x3c0814100c06,0x300814100c06]
set_option maxHeartbeats 0 in
theorem cap_l_9_29 : LevelM cap_T cap_d_9_29 := capStep cap_l_8 (decHints cap_H 507 [0xb464663ebeb2b1e4,0x4411c460b7c2df4e,0xbc12b1a0175f46bf,0xdf13713df0e11b13,0xc2df6313df1b4ca2,0xf1186119b19b0b14,0x1e4ef1dfaf1df4b1,0x2df9a2df1341412b,0xf1df2e41610b14fb,0xc62b0ea06b11df4f,0x3df661ba811ef61b,0xb4ea2df63a13df21,0xf1c2df671f613df1,0xdf60b9c2df605c2d,0xc2df4d2df166ddc2,0x2dfbf1df40d2df6f,0xf4b0f2b1e434f600,0xaa2df8a2df441a2d,0xbac2df4040c2df4,0xdf14404d2dfcc2df,0xdf3e3f4102df4dab,0x2b742df02b2b222,0x330b1b032b12b42b,0x1bb1fbb9b3eb1bbb,0x313df1b7d2df3eb,0xc14ad2df01b9d2df,0x2df411b11b1c9b0b,0xb52df0e0822df020,0x2dfbd2df00562df0,0xf0fd2df02e2df0ed,0xdfdd2df5e2df3e2d,0xe0132df0302df4e2,0xdf00662df0c52df0,0xf042f0ae2df00bd2,0xdfce2df6e2dfbe2d,0x7e02b3e0502df402,0x725df0e00b0bd2df,0xc00b13df413df6e0,0x2df3f2df6f2df001,0x10e0702df602df5f,0xe00b001011e02b00,0x8f2df1e01c001013,0xdf11f802df7f2df1,0x2df1cbe42dfcb842,0xe52dfd52df2bcb25,0x11fdd2df11fcb1cb,0xf6e2df11f0b11f01,0x3dfcf2df0111f111,0x2df1df2df3f2dfc0,0x3df103dfff2dfef,0x1b0eb8bfeba02df2,0x62df2b1b162df0e4,0x42febebfd2dfeb49,0xebee2dfde2df0eeb,0x2df1b01c00ebeb0b,0xf1b903df803df4df,0x77f3afb02df613d,0x10f52df1b00a42df,0xe2df02b1bc62df10,0x1bc1bc8e2df01b0,0xb1b1b011b1c00b1b,0x813df013df17d1bb,0x2df613df1b303df1,0xf42df4b42df80fd0,0xf2b4d62df4410e4,0xe2df80f80f1e2df8,0x4f2df0b40180f149,0xf401a13df213df14,0xc4bb44003df1613d,0x9fb9f112dfe02df3,0x1b152df00c42df0a,0x2dfa0a62df0062df,0xf3e2df71f02b1be6,0xc0bcbe2df01b5e2d,0xb1bfe2df0f2df00b,0x8f2df001b6f2df00,0xfc13df513dfef2df,0x613df1b503df603d,0xc6fd6ff02df]) (by decide +kernel)
def cap_d_9_30 : List EntM := decD cap_WS 256 9 [0x2c0814100c06]
set_option maxHeartbeats 0 in
theorem cap_l_9_30 : LevelM cap_T cap_d_9_30 := capStep cap_l_8 (decHints cap_H 42 [0xe4052df4d42df01f,0x2b4072df44b62df0,0x2dfb0fcd4e2df01f,0xf2df0b0fcd01f4ce,0xf45f2df0b41f2df2,0xdfc13df513df7f2d,0xfff2df613df409f2,0xdf012df203df103d,0x66f1cf212]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9 : List EntM := ((((cap_d_9_0 ++ (cap_d_9_1 ++ cap_d_9_2)) ++ ((cap_d_9_3 ++ cap_d_9_4) ++ (cap_d_9_5 ++ cap_d_9_6))) ++ (((cap_d_9_7 ++ cap_d_9_8) ++ (cap_d_9_9 ++ cap_d_9_10)) ++ ((cap_d_9_11 ++ cap_d_9_12) ++ (cap_d_9_13 ++ cap_d_9_14)))) ++ ((((cap_d_9_15 ++ cap_d_9_16) ++ (cap_d_9_17 ++ cap_d_9_18)) ++ ((cap_d_9_19 ++ cap_d_9_20) ++ (cap_d_9_21 ++ cap_d_9_22))) ++ (((cap_d_9_23 ++ cap_d_9_24) ++ (cap_d_9_25 ++ cap_d_9_26)) ++ ((cap_d_9_27 ++ cap_d_9_28) ++ (cap_d_9_29 ++ cap_d_9_30)))))
set_option maxRecDepth 16384 in
theorem cap_l_9 : LevelM cap_T cap_d_9 := (LevelM_append (LevelM_append (LevelM_append (LevelM_append cap_l_9_0 (LevelM_append cap_l_9_1 cap_l_9_2)) (LevelM_append (LevelM_append cap_l_9_3 cap_l_9_4) (LevelM_append cap_l_9_5 cap_l_9_6))) (LevelM_append (LevelM_append (LevelM_append cap_l_9_7 cap_l_9_8) (LevelM_append cap_l_9_9 cap_l_9_10)) (LevelM_append (LevelM_append cap_l_9_11 cap_l_9_12) (LevelM_append cap_l_9_13 cap_l_9_14)))) (LevelM_append (LevelM_append (LevelM_append (LevelM_append cap_l_9_15 cap_l_9_16) (LevelM_append cap_l_9_17 cap_l_9_18)) (LevelM_append (LevelM_append cap_l_9_19 cap_l_9_20) (LevelM_append cap_l_9_21 cap_l_9_22))) (LevelM_append (LevelM_append (LevelM_append cap_l_9_23 cap_l_9_24) (LevelM_append cap_l_9_25 cap_l_9_26)) (LevelM_append (LevelM_append cap_l_9_27 cap_l_9_28) (LevelM_append cap_l_9_29 cap_l_9_30)))))
def cap_d_10_0 : List EntM := decD cap_WS 256 10 [0x8180c201c0455,0x3c08180c201c0455,0x814180c201c0425,0x8180c201c0425,0x814180c1c0425,0x818201c043aa6,0x8180c201c0572,0x8180c481c0492,0x90c180c201c0492,0x810180c201c0492,0x814180c201c0492,0x5008180c201c0492,0x50180c201c0492,0x814180c1c0492,0x810180c200492]
set_option maxHeartbeats 0 in
theorem cap_l_10_0 : LevelM cap_T cap_d_10_0 := capStep cap_l_9 (decHints cap_H 682 [0xf13c12a0df1e1ebf,0x20f120f1a8f17e1d,0x20f3c20f98f2a0df,0x3fb2f162f0e120f1,0xdffbf162f1d4f11e,0x2f162f3c1b8f1cc0,0x2a0dfee1c8fe4f16,0xe120f2e12522c0df,0x62f51168f8e166f3,0x3f0e156f1162f2e1,0xbb30fbd2bb280e25,0x28cf2284f0df278f,0xe2f22bb235f30f2c,0xd815f21c8224f2c2,0x1c8d3fbb96fbbbbb,0xd230f30f29f839f2,0x6f2ee0df09f0ebbb,0x6fc6f30f30fbbbbe,0x9cf0ebbbd30fbd2d,0x1c2cad0dfcbf219f,0xfbb30fbd30fbba6f,0x2f2c1c7f0df7cf36,0xbb2cb6f30f2c04fc,0x1c34f1c1c2cf2fbb,0x1c07fbbf8fbbbbbd,0xebbbd30f30f8f0df,0xbbbb69f9f0dfe8f1,0x2cbd0df0ebbbd30f,0xfbb30fbd30f6cf1c,0xf30f2c1c38f5cf17,0x2c03f32fbbbb2cd2,0x1dfbbbbbd1c2c14f,0x1cdbf1c1c45fbbb0,0x86f30f30fbbbb76f,0x6f0ebbbd30fbd05f,0x3b00e3b901df59f0,0x3b3bb41df0e3b00e,0xb3df79f3b3b349df,0xdf0e01e01ef2e3b9,0xb30e0dda00fe0910,0xe38e1df0e3cc2e39,0x4d90f4dc1ff20df1,0xf6f3e38e01ef5b5b,0xf20df90f3354f3e3,0x37b37b1e344f1e5b,0x9df3310e37a1df1e,0xfc1f4dadf37b33a4,0x8e01ef114dad4dc1,0x33c9cdf1e3b9f3e3,0xf1e1d30dfadb11df,0xba49df11e320e389,0x1ef7b0e2173df38,0xc9cdf31d57f5c38e,0xdf5c3df35c237b23,0x5c3dfcc611df2d10,0x2df1d39b9b1d115c,0xe3102df5c334c392,0x9df0c1d13ce1df71,0x173df30ca49dfa4,0x3f1d31d8e01ef7b0,0xcdf11dbb8df1d1d8,0xbcf600e3a9f5c3c9,0xf13230b0e3115ccc,0x7b22cc8df38ba49d,0x1d27f5c0e38e01ef,0x5cccdcf2010e3233,0x15c4bfc0e1c2f211,0x13139f1df1144f5b,0x73df1fba49df49f9,0x1ef8e01effb10d1,0xcdf11d115c7b6b8e,0xf11313189f115cc9,0x1dd9df14bcc0f30d,0xb4bfc6b01891df10,0x1ef1df599f15c5c4,0x3df0dfbfba49dffb,0x1fb6bfb4bfb0d017,0xdf1ccf15c5c4b00e,0xf15c5c4bc9cdff30,0x303f30df05c4b5ac,0xf35c24b30b2038af,0xa49df8b3e12df154,0x17b8b28b4b8b2c2c,0xa9f5c3038e01ef8b,0x5c4b1323121df5c,0x30df1c9cdf2a11df,0x4f8cf2115c5c4ba,0xc57f5c4b34c83f03,0xf3c42df603b52df5,0xfa4f0c0c252df1f6,0xc00c4b0ca4f0173d,0xdf83f38e01ef0c10,0x121df5c27f5c3c9c,0x37f083f4b1b9f363,0x615c5c4b83f183f]) (by decide +kernel)
def cap_d_10_1 : List EntM := decD cap_WS 256 10 [0x8180c201c05ba,0x818201c043aaa,0x81822101c043a,0x81820481c043a,0x81a20201c043a,0x8189c201c043a,0x9e018201c043a,0x81018201c043a,0x81418201c043a,0x2240818201c043a,0x5c0818201c043a,0x3c0818201c043a,0x500818201c043a,0x5018201c043a,0x814181c043a]
set_option maxHeartbeats 0 in
theorem cap_l_10_1 : LevelM cap_T cap_d_10_1 := capStep cap_l_9 (decHints cap_H 671 [0xe39b1d7b0e1d9b1d,0xe1d10e33bf0e3cc0,0xe1d8e01ef4efd331,0x33d9f1e31d1de9f3,0xb00e3b221df1e100,0xe3b00e3bf31df0e3,0xdf8e05d5dfc21df5,0xdddd7e04d3df05d3,0xf3b7b5df03b3b0e0,0x4c3e03b03b0349d,0xc4e0dc03fe07b07b,0xdf0e0d21dfa0e0d,0x21dfadc0af3baaa4,0xf331dfdd031dfcbf,0xc1f7b4d0ec1f4dc1,0xc1fc1f4dc1fc1f7b,0xa0ac1f4dc1fc1f4d,0xaddd7facbaa141df,0xfcb841df131df0cb,0x531dfdd731df231d,0x31df431dfcb831df,0x79f3b3b05c9df3b6,0xdc20dc3b03b9b3df,0x7bdc7b24c2dc2dc2,0xdc20020dc2dcdc20,0xdf6c20740df06c00,0xe31dfdcdc2002f21,0x23b020e06c6c0dc2,0x7b6efd740df0e0dc,0xf00abf003efd7bfd,0x2a6af20abf0d51d,0xf85f2082df0082df,0x5f087f2041dfa40d,0xf03b3b03b03b3af7,0xb07b04c9e03b5c5d,0x77f031dfdc02fe07,0x521df03b6e0dc3e0,0xc0a4f00c0c3e0,0xc07b07b0c0e00c,0xbb8df0e0d51df1e,0xb7f0451df0008f0e,0xa7f3e0fcfa85f0e0,0x921df3b0e06c21e0,0xc8b2c6c0dc2a21df,0x2c8b0e2c8b8b2c22,0xc8b2c7b2c7b8b2c2,0xf451df006af2002,0xf047f085f2007afa,0x5f2731df231df0a0,0x741dfecfa0fa0f05,0x1ef3bb6f35f97f2,0xf3bdc1e01ef3b01e,0xdfc21df3b3b075ed,0xdc00dc0dcdc005d5,0x7bdc7b04cdcdc00e,0x740df06c00740df0,0x331df6c6c0dcdc00,0x6c0dcdc931dfdcdb,0xdf00abf0dcdc006c,0xca3b0740df0e0740,0xbbf0aabf0abf0d,0x7b0bbfabbf0dbbbf,0x8f00abfabf07bbbf,0xdba67f47f0abf000,0x87faa31dfaf41df,0xdf8a7fa00051dfdb,0xdddbdd77f52ddd21,0xf2220f220fdc23b,0x220f220f20f220f2,0xcf8287b20f7b220f,0xf208f41dfdb8c7ff,0xdf531dfdd55f2587,0x7f205151dfdb5831,0xe06c0e098f2c0df9,0xdfb0dc6c3b06c6c1,0xfb0e0dfb00dfb0d0,0xf07b0d7bfb1e0dfb,0x51dfdb00a0f0075,0xdfa0fa0f0a7fdb00,0xf151dfdb631df431,0xfa0f0097fdb1af2a,0xb06c0e06c0e0dd9d,0xd0dfb00dfb0d0df,0xdf0a0f003af00dfb,0xfd31dfa0fa0f0251,0xc06cb21df2e0351d,0xb2c2c8b2c2c8b2c6,0xfb7f002c8b2c2c8,0x67f0751df0361dfa,0x51df651dfa0fa0f0,54010]) (by decide +kernel)
def cap_d_10_2 : List EntM := decD cap_WS 256 10 [0x8101820043a,0x8180c201c049a,0x810180c20049a,0x814180c201c0462,0x8180c201c0462,0x814180c1c0462,0xab8180c201c0466,0x810180c201c0466,0x814180c201c0466,0x5008180c201c0466,0x50180c201c0466,0x814180c1c0466,0x810180c200466,0x8180c201c0576,0x8180c201c058a]
set_option maxHeartbeats 0 in
theorem cap_l_10_2 : LevelM cap_T cap_d_10_2 := capStep cap_l_9 (decHints cap_H 676 [0xa4f6c0065f0e06c0,0x4f0c0a4f0c0a4f0c,0x7afa0f0a4f0ca4fa,0xfd7ff7f0361dfa0f,0x161df0a0fa0f0c7,0xbb1df030bbbb009b,0x7b0cc0521df3b00,0xc0c05f1df05b09b,0xdf0c0e00c06b3df0,0x9af7e00c000c0974,0x32df7e0461dfa2e0,0x9b04b04c065f0e07,0xc0e00c0352df0e0,0xdf00c0c00c0974df,0xf0861df2e00c06b3,0xf9e0561dfa00961d,0xdf02bb225c3223ba,0xc28b0e2124b0b921,0x2022c28b2974df22,0x1df4b220205af5c8,0x22a5f5c274f202d6,0x27b2a91df29b0e2f,0xdf3b721df0bbbb5c,0xb6b5c27b4bcc2a21,0x8b22c8b2c6f1df25,0xf8b2c2c173df2c8b,0x2c8b2c5c8b4b974d,0x20faf05c5c4b0020,0xfc61df5c24bc9cdf,0x5c4b6c05c4b2e61d,0x821df0b91df2005c,0x5c24b4b0b2b21df0,0xb2cf12df2a61df6b,0x8b4b974df8b0e2c8,0xb2c173df2c8b8b5c,0x5c671df5c4b002c8,0x5c4b571df020aaf,0x4b6c0c9cdf2271df,0xf2471df371df5c5c,0xb6b5b15b15b03f32,0x3df5bfb7b0e6b0e5,0x5df6b0116b116b4d,0xb10d5b6b7b6b5bc9,0xb4c113a22df719b9,0xc1de1df715b15b04,0xe14d3df10c7b000,0x1b5f00e1bb8df110,0xb0c95df0c71df001,0x302df1154f311315,0xf215b15b40f4b0b1,0x18b7b2c2c8b12f1d,0x881df40f0e14d3df,0xdfd71df01e16c0e1,0x15b40fc95dfdce71,0xfc5b15b15bf2f24f,0xb8e8df5bfb0d0d4b,0x5b40f0e15b40f7b6,0xdf5b5bdc06c5b0e1,0x4f5bc91df105b08a,0x5bfc6b05bcb1df14,0xb0d0fb1fb10d6b4b,0x100e17bfb6bfb0f,0x40f40f16c1db140f,0x101c95df6c0e0db1,0xf6b4b10b6b01c9f,0x12df081dfa61df14,0x2c8b2c8b2c2c8b1a,0xf01014d3df2c0e8b,0x11e7f1981df40fb5,0x5df6c16cf71df0e0,0x14fcaf140f40f1c9,0x4c6b01832df1f6f1,0xf581df0140f6b4b1,0xc00ca4f00c1d42d,0x6c14d3dfa4f0e0c0,0x81df40f881df40f1,0x481df0e011daf19,0x140f40f1c95df6c1,0xb0e130e19b1781df,0x7b1ae1df14b1cc13,0xbbf0cc9df2e19b1,0x1df3e1c81df6e10e,0xb1a81df1e10011b8,0xb1cc13b0e17b0e19,0x9df1e17b1be1df14,0xe126b220f6b0e1a4,0xe1e81df3e1f81df6,0xd81df1e16b6b0]) (by decide +kernel)
def cap_d_10_3 : List EntM := decD cap_WS 256 10 [0x8180c201c05c6,0x5008180c201c05c6,0x50180c201c05c6,0x8180c21bc1c06,0x8180c214c1c06,0x8180c20f01c06,0x810180c20481c06,0x8b0180c20481c06,0x814180c20481c06,0x5008180c20481c06,0x3c180c20481c06,0x50180c20481c06,0x814180c481c06,0x3c08180c481c06,0x8180c20a41c06]
set_option maxHeartbeats 0 in
theorem cap_l_10_3 : LevelM cap_T cap_d_10_3 := capStep cap_l_9 (decHints cap_H 640 [0xfdb36be91dfdb9b0,0x6b7b0cc6b3b0db1d,0xb0bbbb0d0d7b6b0d,0xb0dfb0fb0d0fb6bf,0x1df04d3df0dfbfb6,0xf06c0db040f1e009,0xdf6c0e0dbac40f40,0xc0db1db10d0d0c95,0xbb90d0d5b6b0d4bf,0xd9fb0d9fb6b0d0d,0xdbac40fdb0db040f,0x9dfdb06c06c0dbac,0x99f6bf91dfdb00dd,0x4b0fc6b00eb1dfdb,0xfb0d0fb6bfb00d6b,0x4d3df0dfbfb0dfb0,0xdb040f1e0191df0,0xe0dbac40f40f06c,0x31d9b3e1dc95df6c,0xdf4e1d1efdccfdcc,0xe39b1d7b0e1d922,0xe310e3ce1df0e3cc,0x1df14b1ecc338af1,0xbbf0119b71171189,0xdf7171170e15b0e0,0x73b1173175b5ba22,0x77b5bde1df74b1cc,0x15b0015bc9f1e19b,0x7b0e3033c91df15b,0x3bb0e39b3112e033,0x303082df3a74df3e,0xe39b9b1e3cc0e313,0x1003302e3bf1df11,0xb39b6aa30c36301e,0xdf3360e3a32df339,0x2df7c334c313bb8,0x1bf7c34f1df71e32,0xb7c60a1df6ec10e3,0xacac131df3f0f315,0xc0e3132dfac0e34d,0xc5b37cac33ac1e3e,0xac5bac5bf20dfaca,0xf231df4d38b37c5b,0x232df7c2e34dc61d,0xf10e3ec37c30b0e3,0xdf2a1df1a1dfec18,0x9f5a1df125b7cf20,0x5b431df1fb5be8f0,0x1315bac15b4daccb,0xbf5b1acac4bfc5b,0xfac1a0df5bf9f913,0x3e308adf5b5bf20d,0xf7e311252531dfec,0xf1e30f1df3e3032d,0x8f15a1df1e1ec518,0x9f1fbcb44f5bcb1b,0xdcb631df1a0dfcb8,0xc1df105bcbaccba,0xdf17c7c11a0df0e1,0xb5bfc1a0df05b3a1,0x7c7c11a0df17cac4,0xea1df5a1df4a1df1,0xf34d31a0dfac7cad,0x731df390df8b4d54,0xe61dfd61df4dad4d,0xec3502df3034d14d,0xdf3432df7c1bf7c3,0xac4b30bec03138a1,0x6a1df390dfecad7c,0x9a1df17cac1ec1ec,0x313ee0dff9fba1df,0xacdb831df0a0df5b,0xf1310e30e15b5bdb,0x5b35b3135b33332d,0xb115b5becac912df,0x7b2e3f9f110bf5b5,0x11a9daa31dfec0e3,0xcc2e3532df6e39b3,0x39b9b1e31f1df0e3,0xe31b1df339b5df3,0xeaf1e1ec9d2b1df1]) (by decide +kernel)
def cap_d_10_4 : List EntM := decD cap_WS 256 10 [0x8180c20d41c06,0x5008180c20d41c06,0x50180c20d41c06,0x8180d20201c06,0x8180cd0201c06,0x8180d00201c06,0x814180c9c201c06,0x878180c9c201c06,0x5008180c9c201c06,0x50180c9c201c06,0x8101828201c06,0x81828201c06,0x8141834201c06,0x81834201c06,0x90c180c201c06]
set_option maxHeartbeats 0 in
theorem cap_l_10_4 : LevelM cap_T cap_d_10_4 := capStep cap_l_9 (decHints cap_H 631 [0xdcb1afec0e37b2e3,0x2e37c5e39b311cba,0x1e3bb11e37c0e3cc,0x17c1e1ecad10e37c,0xc11cbaccb12af1fb,0xc5b1ac4bfc11311a,0x17b1df0e1acbb117,0xecac7a0df16b1df9,0xcb99f1cb1dd9df11,0x1df7a0dfcbacf1fb,0xf101cbaccbadcbd3,0xc7c17a0df0e12c1d,0xfc7a0df013b1df17,0x7c17a0df17cac4b1,0xd8b1df4af4b1df7c,0xf7b5e17a0dfac7ca,0xf0e15b220f220f20,0xb832df3e19b175bd,0x302df0e15dadf115,0xf14b1cc13b115b5b,0x250df5117b5b2f1d,0x7b4e3cb1df15b15b,0xfb40df041dfc50df,0x9b0e30e5bb40df21,0x1e39b3e3932df3e3,0x1df0e3cc3e3402df,0xbadf5bc50df21f3f,0xc7b5e3fb1df0e5b1,0x5e315ba8ca141dfe,0x2df1e39b3e3a32df,0x34f1df0e3cc3e350,0xf15b15b31f8c9b0e,0x33fd228b38b30c1d,0x339b39bc32df531c,0xb39b20e30b311e32,0x523c1df2013ed239,0x2733fd227334f211,0x1574c1df7071e373,0xdffb175ffb12cf77,0xed79b11ed11fd091,0xdf4b0aadffc11311,0xf11fb1df5b1ed0aa,0xbc173f97313df1d,0x1fb1dd9df11740df,0x3af0fbfb221df1fb,0x6d01fb191dffb0fb,0x1ed51518c1ed0101,0xdf4b08adf1fc5015,0x1df51c1df1ed508a,0x75e060700bc0e0ff,0x1e4cb32df7060e0,0x6f32df700bb8df0e,0x6702df0dc1df060,0x4c4c8c1df69c1df7,0xb0bcf00cc1df74e0,0xc71df0e0521df3,0xf04c4c00e4cb70df,0x7c1df3b342dfb70d,0xa1dfc70dfc70df0,0xbc1df3b4c4cac1df,0xdf220c70dfc70df0,0xf2202921df002a11,0x2df2002d71df0274,0x2df81f6d1df1e060,0xd1df01d1df20064,0x1a1df081f030f200,0x8d0e0b02df26a1df,0xc1dfec1df81f81f0,0xf00d6fc6f5d1df2f,0x1df0e0a21df3b0dc,0x1f0e03b3c1df00e7,0x30f30f3b2d1df08,0x3d1df2a1df30f30f,0x1f81f04d1df3b03b,0x2cd10df8b8b38b38,0x17b8b5c28b5c4b8b,0x2df5c3d10df0e38b,0x1df29b3b52df5c10,0x5c233c9cdf2313ce,0x7a1df3bb5cbb27b3,0xbd10df5c5c3df4b1,0xf1cc26c1df5c1df3,0x15c5c5c3df4bd10d,0x49f25b]) (by decide +kernel)
def cap_d_10_5 : List EntM := decD cap_WS 256 10 [0xab8180c201c06,0x8e4180c201c06,0x87810180c201c06,0x3c0810180c201c06,0x300810180c201c06,0x81440180c201c06,0x840180c201c06,0x8b0180c201c06,0x87814180c201c06,0x5c0814180c201c06,0x3c0814180c201c06,0x2c0814180c201c06,0x878180c201c06,0x15008180c201c06,0x505c08180c201c06]
set_option maxHeartbeats 0 in
theorem cap_l_10_5 : LevelM cap_T cap_d_10_5 := capStep cap_l_9 (decHints cap_H 709 [0xfb0d0fb0d0fb1fb1,0xe1fbfb5b7bfb0d6b,0xe1dfdb9b140f0100,0x3140f40f16c115bd,0xb3b0e015b2f1dfdb,0x5b5bc95df6c5bcc6,0xfcfc0d0d7b5b0d0d,0x5b5b7b0e5b2e01e1,0xbbb5b15b9b5b03e1,0x15b35b01e15b15b5,0x5bcc5b3b5b005b5b,0x7005b5b9b5b4b0e,0x8df037070670c070,0x1df700731c0670bb,0x8f7717104c07079c,0xc12461dffcf70f1d,0xe1bb8df135bf0e10,0x2df179b19b852df0,0xdf1313622df3c165,0x62fac1df8c1df870,0x6bf165b3c4b3c4c1,0x70b2f173f170e1,0x7bb8df0770760c07,0x73671722df06700,0x1704c0707cc1df7,0xa5f8b1ecfcb1b3f7,0x1e13e52df7c0e1cb,0xe1bb117c131111f,0x1df790df0b1512df,0x7c7c4b11ffc1dfec,0x2e119f9cfee1df12,0xcbadcb741df790df,0xb7c3e15b5b7b0e5b,0xb7c1e15b5b15b9b5,0x5b15b5bbb5b15b35,0xe5bcc5b3b5b11fad,0xf37c5b5b7c5b4b0,0xff90dff0fb11df3f,0xacf0f7cadf0f841d,0x3f0f5b7bf0fb61df,0xdf7c202df7c3ec0e,0x4f1dffe1df9b3f52,0xb7c337c7c33ec313,0x12df0f1df13bb7cb,0xbccec3bacec7cad9,0xc5b5b7cac5b5bec5,0x8b29c1e2fcfc7ca,0x1c23062df5621c2,0xd1df2028a1df03eb,0x12150b7d1df20eb1,0xf47f01163f239f22,0xf7d0e11c118b10fa,0x3bc11379b19b162d,0x11b1df13322df1e1,0xd1df0d1df0122df1,0xb7d4b7d0b1740df2,0x73f720e1af1df185,0x18b11e218f0df29f,0x32113113262df50e,0xf28d18f13dd01ef1,0xb12114b50b123d1d,0xf19f0df23c122e15,0x462df58288b3e2fb,0x9a1df25128d23821,0x25d1df28d2ba1df,0xee1df1250b0e1df2,0x5f09c37302f2cbf2,0x17b7971df29c0eb8,0x373ed737331c039c,0xdf3b0eb013ed23eb,0xded1eb1cc72bf8d1,0x134cff4f73f75b1e,0x1250f220f330df13,0x3252df1310e37b3e,0xe12df1313119b311,0xf50f117b17b31133,0xc13b115d3df1330d,0x149f14b19f1df11c,0x119dbfb191db11cf,0x17d79b19b6d5b17d,0xdf5b190fc191131e,0xd979b19b9114b20b,6]) (by decide +kernel)
def cap_d_10_6 : List EntM := decD cap_WS 256 10 [0x305c08180c201c06,0x503c08180c201c06,0x2c3c08180c201c06,0x18c08180c201c06,0x305008180c201c06,0x2c5008180c201c06,0x3008180c201c06,0x2c08180c201c06,0x3c5c180c201c06,0x505c180c201c06,0x503c180c201c06,0x3050180c201c06,0x2c50180c201c06,0x814100c201c06,0x814180c9c1c06]
set_option maxHeartbeats 0 in
theorem cap_l_10_6 : LevelM cap_T cap_d_10_6 := capStep cap_l_9 (decHints cap_H 710 [0x7118c177117a71a1,0x17197bd1df707173,0x3c2dbfb191dbc3f7,0xe130bf5b13c131e1,0xdf5b193a0dffc191,0xf13c91e19114bdd9,0xe12130e150e212e4,0xf1e1922e1df28d20,0x87f62f1373a3f253,0x73733137b71e1252,0x122df131373652df,0x11cc73b0e162f513,0x2df082df4b1df1df,0xb90edb0cf173f708,0x6d907d6d6dfbdb9d,0x19193a1df7d6d919,0x10fccd1df9090909,0xdb9dbdbc4f9dd9df,0xc91919e0f3cfbdb2,0xf919ea1df94a1df3,0xdf90993f993f6b1d,0xf5f9dd9df15fc3e1,0xa910e0a7f00176d1,0x76d176d17b7291df,0xd7d1bc176d017d71,0x910073f7316bf117,0xcc7ad1dfdd1df3b0,0xdf212116f26f6d91,0x91df22125297f890,0x13c3c101f0e17b25,0x12173f29b1af1df1,0x3c51f9f5a1df13c2,0x1e1df4e1df3b8d91,0x113e5f33f3c91cc2,0xf8f41dff80df13,0x52df131133131e18,0x3322df1313119b38,0xe15bf00f12b1df13,0xb19b1af1df116bf3,0x1df00106d1d4f119,0xdbfb9a81df10e005,0x9b17d0106d116d19,0x1eaf17d7d1bc196d,0x100af1df91df1df,0xd9dd9df14b190fc9,0x1a1f16d99bbb9b16,0xa1f151df3a0dfa1f,0x9dbfb9d81df1a1f5,0x1013c3c13a0df0e1,0x3c51516bf91df1df,0xfc9013c597b1df31,0x908adf14b193a0df,0x8f56f3c9bbbb113c,0x251df00ccf06d0c,0xfb9391dfdb9db0e,0x6d007d0e06d08c6d,0xdf93b1df7d7d0bc0,0xf1df99b1df95f002,0xd1dffd1df0090e0f,0xe5e0f48f58ffc9e,0xf59db0e5351df93f,0x3fe0f5e0ffb9691d,0xf002df9e0f3c3c59,0xc0e593fff1df90e0,0xc58b1df4af4b1df3,0xdf6e1df093f993f3,0x61c323f22ffc95e1,0x451df0ababa9f3ab,0x1c1c03ab1ab8600b,0x1c3562dfc32df1c3,0xf6bb8df1c9b30b0b,0xb03162df11c3062d,0xdf11bf31c60330b0,0xd1df00bdc1df0622,0x6169b1c9b00b10b6,0xbd9f38b3f8f96f81,0x18b28b08b6af08b8,0x3562dfed1c03038b,0x4b330b2031321c9b,0xdf3ed29bbb9b3ed2,0x2df0e0122df1402,0x15f21eded1bc126]) (by decide +kernel)
def cap_d_10_7 : List EntM := decD cap_WS 256 10 [0x81418341c06,0x81440180c1c06,0x87814180c1c06,0x5c0814180c1c06,0x3c0814180c1c06,0x2c0814180c1c06,0x814100c1c06,0x810180c20f006,0x810180c204806,0x810180c9c2006,0x81018282006,0x810e4180c2006,0x87810180c2006,0x5c0810180c2006,0x3c0810180c2006]
set_option maxHeartbeats 0 in
theorem cap_l_10_7 : LevelM cap_T cap_d_10_7 := capStep cap_l_9 (decHints cap_H 745 [0x271df0e0b21df0e0,0x1fe02df2e0f71df0,0x2df0902df0762df8,0x1f81f0c02df0e0a0,0x5f86fd02df802df8,0xcb651df790dfcb10,0xdf8bcba61df1cbad,0x1f1cb1cb471df371,0xa62df7c522df7c11,0x11312df1d12df101,0x90df0b11f0111fad,0x4b111f111f802df7,0xdf412df7cac17cac,0xdf02006f712df612,0xb2a71df1e20eb751,0xdfed1c00eb02e7f8,0xdf0eb08c01c00b62,0x12dff02df00eb902,0x2dfeded0eb00beb0,0xdf2c12dfb12df231,0x1c1d1ff3fdbf222,0x1010571df0e067f0,0x1c0101c18b0b81df,0x1c018c1c1c62df7d,0xc01bc1bca02df0e0,0x17d8c4b17d7d10bb,0x812df1422df022df,0x90df2176f222df8c,0x81df1210e25255f4,0x622df3c180f18b2e,0x322df1121d62df3c,0xdf8d80f5122df101,0x3c10b20180f12b02,0xb512df13c214b13c,0x9fe6f3c2bb1bb125,0xc90df28cc0df68f6,0xf22caf0e252a51df,0xdf3c801f88b2791d,0x2df828f62df3c822,0x5222df208422df02,0xfc90df2d02df8d3c,0x2112df212df08d01,0x12df412df3c3c50b,0x2f901df59f712df6,0xbb7f0abab1c0a2f1,0xabb5fab671dfab00,0x62df1c1c00b0b1c0,0x2df0c62df1c1c0b,0xc00b00be02df00b7,0xdf522df722df01c1,0xe030c003b01df822,0xb004b34c00301064,0x52df452df01039b9,0xe22df0d22df03039,0x4df61e0130b22df6,0xf3c22df6100101a7,0xdfd5fb9f30cd5ff6,0x6ad5fadd5fd7fa80,0xfac4b34cec03d5f1,0xdf603f52df7c132d,0x7c232df7c3ec3152,0x2df032df163432df,0xc16f22df2decad33,0xce9f30c3617cac1e,0xc00c00cd51df00c0,0xfedc32df53530c10,0x34c703137033562d,0xbbb33ed7bb8df4b3,0x652df7932df3ed7b,0xded1bc17b32df0e0,0xdf2e065f0037f71e,0xc70df0d32df00481,0x662dfc70df542df,0xc042dff22dfe32df,0xfc70df0142df04c4,0x1442df242df0c70d,0x10101000c0013e0,0xdf101962df0d52df,0xe04c001001101052,0x2df1e019b04b1010,0x709c0ebf7f09c6b4,0xb69cdaf0c7b71df5,0x6b62dfed062df56e,0x32df0eb0560b22df,0xc7842df742df007e,0xe42df70eded0eb04,0x5f3cf752df7f42df,0x179af1e008f0012,0xf7d1bc10c7c81df1,0x11711c62df7d162d,0x52df7532df1852df,0xdff32dfb60df0e06,0xd7d14c701bc17342,0xb017d7bb8df14b17,0xf70f17d7bb1bb775,0xdf70f570fc7f870d,0xf81df170f170f561,0x3c262df51510c70f,0x2df032df151d62df,0x42df870df5bf533,0xc3c14c5015bf15bf,0x2df552df13c54b13,0xe3f66f752df501a5]) (by decide +kernel)
def cap_d_10_8 : List EntM := decD cap_WS 256 10 [0x300810180c2006,0x814100c2006,0x814100c06]
set_option maxHeartbeats 0 in
theorem cap_l_10_8 : LevelM cap_T cap_d_10_8 := capStep cap_l_9 (decHints cap_H 119 [0xf7baf1e0161df006,0xc60c7491dfa0781d,0xe62df7d362df7d6b,0x2df552df67c22df6,0xe0752df7632df6a5,0x7442df242df13f0,0x4c78bfa42df00bc,0x6f88fb42df007d7d,0x10fabab121df27f4,0xb5afab861df0b7af,0xb10f10fab881dfa,0x62dfe22dfd22df0b,0x432df232dfb62df0,0x2df10fd62df262df,0xf0b642df10f0b54,0xf062df9bc52df0b1,0xdfe52df362dfd52d,0x61df10f07fd3f462,0xfabaafab961df0b3,0xb662df10fab981d,0xf0b10f0b762df10f,0xdf962dfb62df862d,0x45ff62dfa62dfe62]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_10 : List EntM := (((cap_d_10_0 ++ cap_d_10_1) ++ (cap_d_10_2 ++ cap_d_10_3)) ++ ((cap_d_10_4 ++ cap_d_10_5) ++ (cap_d_10_6 ++ (cap_d_10_7 ++ cap_d_10_8))))
set_option maxRecDepth 16384 in
theorem cap_l_10 : LevelM cap_T cap_d_10 := (LevelM_append (LevelM_append (LevelM_append cap_l_10_0 cap_l_10_1) (LevelM_append cap_l_10_2 cap_l_10_3)) (LevelM_append (LevelM_append cap_l_10_4 cap_l_10_5) (LevelM_append cap_l_10_6 (LevelM_append cap_l_10_7 cap_l_10_8))))
def cap_d_11 : List EntM := decD cap_WS 256 11 [0x8180c201c0492,0x818201c043a,0x8180c201c0466,0x8180c20481c06,0x8180c9c201c06,0x810180c201c06,0x814180c201c06,0x5c08180c201c06,0x3c08180c201c06,0x5008180c201c06,0x50180c201c06,0x814180c1c06,0x810180c2006]
set_option maxHeartbeats 0 in
theorem cap_l_11 : LevelM cap_T cap_d_11 := capStep cap_l_10 (decHints cap_H 583 [0xcc910df35cf39b1d,0x2f37f0df12fbb3cc,0x7b208df7b7b76f12,0xafdf4e7b922df0e,0xd48fb3f1dcc1d31d,0x6f16f345bdfcc311,0xcc1cc910df1a2f32,0x23f88fabfc4fc3f1,0xbf46f2c0dfa0febf,0x8fabf98fabf9e7bf,0xb2fa0fe4fabfc8fb,0xfa8fa0f53f0cf56f,0x122f5bc2f19b5bd4,0xc350df350df5b09f,0xe7b8f0df2cfbb5bc,0xf1350df0e1c82df9,0xf1350df115bd1fd8,0xdf350df15bf3f63,0x5b454df350df5b35,0x1f22f3c1f34cff4f,0xfe90dfc1fa2f37bc,0x1f5bc1f7cf20df0c,0xdf0e3ee0df39b3c,0x90df31337f04f3f2,0x5f35fbb3ccf20dfe,0xf103fb6f3f20df31,0xdf5bf20df7c24fe2,0x39b9b32fd2f5bf20,0xf750df7bfd58f3fd,0xf4e9bfd1fdedfd98,0x34f3750df39b9b57,0x750df750df313acf,0xf831dfbb831df3cc,0xdf17f1e8f338fc6,0x6f1750df1750df75,0xc0b3fa4f0e9b9cfd,0xcc0df0bbbb4cb8f4,0x9b57f0e9b0d8f7b0,0xe9b377df0e9b4c0e,0xb89fbbbb4c4cd9f0,0x4f38fcbf8cf0a9fb,0x4f0df19f1e4c78f0,0xdf00ebb4c4ccc4c,0xf16f2c1c07f36f9f,0xbb2cb2f30f2c2c26,0xc63f7b2c66fe3fbb,0xbbd1cacf34f1c1c2,0xf9b1c65fbb89fbbb,0x30f30f05f1c38f86,0x6f03fb6f0ebbbdbd,0x30f30fbbbba11df0,0xbbd30fccbd39f29f,0xf45fdbff8f96f0eb,0xdfbbf10e9bf5fa3,0xbf1bbf7dbbfe4fd8,0x9f5e9b7bbbf3cf1b,0xf05f1b60df10e9bd,0xd17f1f2f179f11cc,0xdf1b60df1b60df7,0x44fe6f1ccb60dfd8,0xf120f107f59fbb1,0xf3c20f53f2a0df2,0xe17b20f25f120f12,0x79f11e9f78f162f0,0xf06f162f117f19b1,0x62f3c24fe2f1a11d,0x1cc62f2a0df162f1,0x5f901dfbb154f69f,0xdc3f0d6d02fe5f4,0x4fbbbbfca8f6a0df,0xdfbd0df0d0d4cff,0xbfc6dd6f6d7b0dad,0xb6d44fe6f6d6d0eb,0xfc6a0df07fb01df9,0x54f69f32fd2f0ebb,0xfcbb45fd3f14fa6f,0xdffcfc6a0df6a0df,0xebbccfc6a0df6a0,0xdf0dc4f0d6d598df,0xd7cfbbbbfcd4f6a0,0x6d0ebbfc6d9cf6d0,0xcf0ebbfc6a0dff6f,0xcfc6a0dffcbb99f6,0xfbbbb2c56f30f2c1,0xbbbbd1c2cf3f2c1c,0xdcf1c721dfbba9fb,0x11df30fbbbbccf1c,0xfbcf0ebbbd30fbd6,0xf4ca4f48f33fb11d,0x1fa4f68fbbbb4cc8,0xb65fbbbb4c4ca4fd,0x7f221dfb9f721dfb,0xb0e4c27f0e4ce9f3,0x521df121df0eb]) (by decide +kernel)
def cap_d_12 : List EntM := [([0, 1, 2, 3, 4, 5].map xN, 10, 2)]
set_option maxHeartbeats 0 in
theorem cap_l_12 : LevelM cap_T cap_d_12 := capStep cap_l_11 (decHints cap_H 34 [0x5f140df7b02f7b9b,0x3f9b7ba3f7bbb7be,0xf9bc4f23f9b4c9b3,0x3f22fbb4c140dfa2,0x140df4cbb12ff5fc,0x16fb3fbb4c]) (by decide +kernel)
theorem cap_root : LevelM cap_T [([0, 1, 2, 3, 4, 5].map xN, 10, 2)] := cap_l_12

def T_raw : Nat := 12249948283887202609
def wit : Circuit := ⟨[⟨.or, [2,4]⟩, ⟨.or, [4,1]⟩, ⟨.and, [0,3]⟩, ⟨.or, [7,5]⟩, ⟨.or, [0,9]⟩, ⟨.not, [10]⟩, ⟨.or, [5,11]⟩, ⟨.and, [9,6]⟩, ⟨.not, [13]⟩, ⟨.and, [8,7]⟩, ⟨.or, [15,14]⟩, ⟨.or, [12,6]⟩, ⟨.and, [17,16]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact lowerSplit (T := T_raw) (Tp := stop_T) (V := 13) (Lf := 10) (p0 := 0) (p1 := 1) (p2 := 5) (p3 := 7) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 10; exact stop_L) (by decide) cap_root h hlt

end PEqualNP.Outside.V_meta_127170__k13_aux

theorem PEqualNP.Outside.V_meta_127170__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249948283887202609 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12249948283887202609 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127170__k13_aux.upper, PEqualNP.Outside.V_meta_127170__k13_aux.lower⟩
