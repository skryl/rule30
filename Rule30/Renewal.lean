import Rule30.Basic

/-!
A variable-length obstruction. Words in this file are listed from the
rightmost physical site to the leftmost, so that the right edge of a
Rule 30 light cone is read first. Neither a supplied alignment nor
unique decipherability of the infinite tiling is assumed.
-/
namespace Rule30.Renewal

abbrev Word := List Bool

/-- All finite concatenations of the two words. -/
inductive Cat (a b : Word) : Word → Prop where
  | nil : Cat a b []
  | cons {w u} : (w = a ∨ w = b) → Cat a b u → Cat a b (w ++ u)

variable {a b w u v : Word} {t : Nat} {x : Row}

theorem Cat.one (h : w = a ∨ w = b) : Cat a b w := by
  simpa using Cat.cons h Cat.nil

theorem Cat.append (hu : Cat a b u) (hv : Cat a b v) : Cat a b (u ++ v) := by
  induction hu with
  | nil => exact hv
  | cons h _ ih => simpa only [List.append_assoc] using Cat.cons h ih

def segment (x : Row) (r : Int) : Nat → Word
  | 0 => []
  | n+1 => x r :: segment x (r-1) n

@[simp] theorem segment_length (x : Row) (r : Int) (n : Nat) :
    (segment x r n).length = n := by
  induction n generalizing r <;> simp [segment, *]

theorem segment_get (x : Row) (r : Int) (n k : Nat) (h : k < (segment x r n).length) :
    (segment x r n)[k] = x (r-k) := by
  induction n generalizing r k with
  | zero => simp at h
  | succ n ih =>
    cases k with
    | zero => simp [segment]
    | succ k =>
      simp only [segment, List.getElem_cons_succ,ih]
      congr 1
      omega

/-- Every finite segment is a factor of a concatenation. The two
unbounded contexts need not come with preferred cut positions. -/
def Domain (a b : Word) (x : Row) : Prop :=
  ∀ (r : Int) (n : Nat), ∃ l s : Word, Cat a b (l ++ segment x r n ++ s)

def Invariant (a b : Word) (t : Nat) : Prop :=
  ∀ x, Domain a b x → Domain a b (run x t)

private def repeatWord (w : Word) : Nat → Word
  | 0 => []
  | n+1 => w ++ repeatWord w n

private theorem Cat.repeatWord' (hw : Cat a b w) (n : Nat) : Cat a b (repeatWord w n) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact hw.append ih

@[simp] private theorem repeat_length (w : Word) (n : Nat) :
    (repeatWord w n).length = n * w.length := by
  induction n <;> simp [repeatWord, *,Nat.succ_mul,Nat.add_comm]

private theorem repeat_get (hw : 0 < w.length) (n k : Nat)
    (h : k < (repeatWord w n).length) :
    (repeatWord w n)[k] = w[k % w.length]'(Nat.mod_lt k hw) := by
  induction n generalizing k with
  | zero => simp at h
  | succ n ih =>
    simp only [repeatWord] at h ⊢
    by_cases small : k < w.length
    · rw [List.getElem_append_left small]
      simp [Nat.mod_eq_of_lt small]
    · rw [List.getElem_append_right (by omega : w.length ≤ k), ih]
      have eq : (k - w.length) % w.length = k % w.length := by
        rw [Nat.mod_eq_sub_mod (by omega : k ≥ w.length)]
      simp [eq]

private def periodic (w : Word) (hw : 0 < w.length) : Row := fun i =>
  w[((-i) % (w.length : Int)).toNat]'(by
    have := Int.emod_lt_of_pos (-i) (show (0:Int) < w.length by omega)
    omega)

private theorem periodic_read (hw : 0 < w.length) :
    segment (periodic w hw) 0 w.length = w := by
  apply List.ext_getElem (by simp)
  intro i h g
  rw [segment_get]
  simp [periodic,Int.emod_eq_of_lt (a := (i:Int)) (b := w.length) (by omega) (by omega)]

private theorem periodic_domain (hw : 0 < w.length) (h : Cat a b w) :
    Domain a b (periodic w hw) := by
  intro r n
  let m := ((-r) % (w.length:Int)).toNat
  let s := repeatWord w (m+n)
  have hm : m+n ≤ s.length := by
    simpa [s] using Nat.mul_le_mul_left (m+n) (show 1 ≤ w.length by omega)
  have eq : (s.drop m).take n = segment (periodic w hw) r n := by
    apply List.ext_getElem (by simp; omega)
    intro i hi gi
    rw [List.getElem_take,List.getElem_drop]
    unfold s
    rw [repeat_get hw,segment_get]
    have e : (m+i) % w.length = ((-(r-(i:Int))) % (w.length:Int)).toNat := by
      have hp := Int.emod_nonneg (-r) (show (w.length:Int) ≠ 0 by omega)
      have e' : (((m+i) % w.length : Nat) : Int) =
          (-(r-(i:Int))) % (w.length:Int) := by
        simp only [Int.ofNat_emod,Int.natCast_add,m,Int.toNat_of_nonneg hp,
          Int.emod_add_emod]
        rw [show -(r-(i:Int)) = -r+i by omega]
      omega
    simp [periodic,e]
  refine ⟨s.take m,(s.drop m).drop n,?_⟩
  rw [← eq,List.append_assoc,List.take_append_drop,List.take_append_drop]
  exact h.repeatWord' _

private def tick : Word → Word
  | a :: b :: c :: xs => localRule c b a :: tick (b :: c :: xs)
  | _ => []

private def evolve : Nat → Word → Word
  | 0, w => w
  | n+1, w => tick (evolve n w)

private theorem tick_segment (x : Row) (r : Int) (n : Nat) :
    tick (segment x r n) = segment (step x) (r-1) (n-2) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    match n with
    | 0 | 1 => rfl
    | n+2 =>
      have e := ih (r-1)
      simp only [segment] at e
      rw [show n+2+1-2 = (n+2-2)+1 by omega]
      simp only [segment,tick,step,e,Int.sub_add_cancel]

private theorem evolved_segment (x : Row) (r : Int) (n t : Nat) :
    evolve t (segment x r n) = segment (run x t) (r-t) (n-2*t) := by
  induction t with
  | zero => simp [evolve,run]
  | succ t ih =>
    rw [evolve,ih,tick_segment,run]
    congr 1 <;> omega

@[simp] private theorem tick_length (u : Word) : (tick u).length = u.length-2 := by
  induction u using tick.induct with
  | case1 a b c xs ih => simp only [tick,List.length_cons,ih]; omega
  | case2 l h =>
    match l with
    | [] | [_] | [_,_] => rfl
    | a::b::c::xs => exact False.elim (h a b c xs rfl)

@[simp] private theorem evolve_length (t : Nat) (u : Word) :
    (evolve t u).length = u.length-2*t := by
  induction t <;> simp [evolve, *] <;> omega

private theorem tick_drop (u : Word) (n : Nat) : (tick u).drop n = tick (u.drop n) := by
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    match u with
    | [] | [_] => simp [tick]
    | [a,b] => cases n <;> simp [tick]
    | a::b::c::u => exact ih (b::c::u)

private theorem evolve_drop (t : Nat) (u : Word) (n : Nat) :
    (evolve t u).drop n = evolve t (u.drop n) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [evolve,tick_drop,ih,evolve]

/-- A new bit beyond the processed prefix is permuted. No later
bits affect it. -/
private def Permutes (f : Word → Word) (n : Nat) :=
  ∀ (u : Word), n ≤ u.length → ∀ v : Bool → Word,
    ∃ (c : Bool → Bool) (z : Bool → Word),
      c false ≠ c true ∧ ∀ b, f (u ++ b :: v b) = f u ++ c b :: z b

private theorem tick_permutes : Permutes tick 2 := by
  intro u
  induction u using tick.induct with
  | case1 a b c xs ih =>
    intro _ v
    obtain ⟨d,z,h,e⟩ := ih (by simp) v
    exact ⟨d,z,h,fun i => by simp only [List.cons_append,tick] at e ⊢; rw [e]⟩
  | case2 l h =>
    intro hn v
    match l with
    | [] | [_] => simp at hn
    | [a,b] =>
      refine ⟨fun i => localRule i b a,fun i => tick (b::i::v i),?_,fun i => by rfl⟩
      cases a <;> cases b <;> decide
    | a::b::c::xs => exact False.elim (h a b c xs rfl)

private theorem evolve_permutes (t : Nat) : Permutes (evolve t) (2*t) := by
  induction t with
  | zero =>
    intro u _ v
    exact ⟨id,v,by decide,fun _ => rfl⟩
  | succ t ih =>
    intro u h v
    obtain ⟨c,z,neq,e⟩ := ih u (by omega) v
    obtain ⟨d,y,ne,f⟩ := tick_permutes (evolve t u) (by simp; omega)
      (fun i => if i = c false then z false else z true)
    refine ⟨fun i => d (c i),fun i => y (c i),?_,?_⟩
    · cases ef : c false <;> cases et : c true <;> simp_all [Ne.symm]
    intro i
    rw [evolve,e,evolve]
    cases i
    · simpa using f (c false)
    · simpa [Ne.symm neq] using f (c true)

private theorem evolve_extra (t : Nat) (h : 2*t ≤ u.length) (v : Word) :
    ∃ z, evolve t (u ++ v) = evolve t u ++ z := by
  cases v with
  | nil => exact ⟨[],by simp⟩
  | cons b v =>
    obtain ⟨c,z,_,e⟩ := evolve_permutes t u h (fun _ => v)
    exact ⟨_,e b⟩

/-- The special case of a pair with different physical last bits. -/
private structure Pair where
  rest : Bool → Word
  unequal : (rest false).length ≠ (rest true).length

namespace Pair

variable (d : Pair)

private def letter (i : Bool) : Word := i :: d.rest i

private abbrev Lang := Cat (d.letter false) (d.letter true)

private theorem mem (i : Bool) : d.Lang (d.letter i) := by
  cases i
  · exact Cat.one (Or.inl rfl)
  · exact Cat.one (Or.inr rfl)

/-- The parser state is the unread portion of the current word.
The empty state denotes a boundary. -/
private def parse : Word → Word → Option Word
  | s, [] => some s
  | [], x::xs => parse (d.rest x) xs
  | y::ys, x::xs => if x = y then parse ys xs else none

private theorem parse_append (q p : Word) :
    d.parse q (u ++ v) = some p ↔
      ∃ r, d.parse q u = some r ∧ d.parse r v = some p := by
  induction u generalizing q with
  | nil => simp [parse]
  | cons x u ih =>
    cases q with
    | nil => simp only [List.cons_append,parse]; exact ih _
    | cons y q => by_cases eq : x = y <;> simp [parse,eq,ih]

private theorem parse_self (w : Word) : d.parse w w = some [] := by
  induction w with
  | nil => rfl
  | cons x w ih => simpa [parse] using ih

private theorem parse_lang (h : d.Lang u) : d.parse [] u = some [] := by
  induction h with
  | nil => rfl
  | cons h _ ih =>
    apply (d.parse_append _ _).2
    rcases h with rfl|rfl
    all_goals exact ⟨[],d.parse_self _,ih⟩

private theorem parse_end (h : d.parse u v = some []) :
    u.length ≤ v.length ∧ (u.length = v.length → u = v) := by
  induction v generalizing u with
  | nil => simp [parse] at h; simp [h]
  | cons x v ih =>
    cases u with
    | nil => simp
    | cons y u =>
      by_cases eq : x = y
      · simp [parse,eq] at h
        obtain ⟨hl,he⟩ := ih h
        simpa [hl,eq] using he
      · simp [parse,eq] at h

private def suffixes : Word → List Word
  | [] => [[]]
  | x::xs => (x::xs) :: suffixes xs

private theorem suffixes_mem (w : Word) : w ∈ suffixes w := by
  cases w <;> simp [suffixes]

private theorem suffixes_tail {w : Word} {i : Bool} (h : i::u ∈ suffixes w) :
    u ∈ suffixes w := by
  induction w with
  | nil => simp [suffixes] at h
  | cons a w ih =>
    simp only [suffixes,List.mem_cons] at h ⊢
    rcases h with h | h
    · cases h; exact Or.inr (suffixes_mem _)
    · exact Or.inr (ih h)

private def states := [] :: (suffixes (d.rest false) ++ suffixes (d.rest true))

private theorem parse_closed {p q : Word} (hp : p ∈ d.states) (h : d.parse p u = some q) :
    q ∈ d.states := by
  induction u generalizing p with
  | nil => simp [parse] at h; exact h ▸ hp
  | cons i u ih =>
    cases p with
    | nil =>
      refine ih (p := d.rest i) ?_ h
      cases i <;> simp [states,suffixes_mem]
    | cons b p =>
      by_cases eq : i = b
      · simp only [parse,if_pos eq] at h
        refine ih (p := p) ?_ h
        simp [states] at hp ⊢
        exact Or.inr (hp.imp suffixes_tail suffixes_tail)
      · simp [parse,eq] at h

/-- An upper bound for the possible starting states of an output. -/
private def Cover (t : Nat) (u : Word) (l : List Word) :=
  ∀ p q, p ∈ d.states → d.parse p (evolve t u) = some q → p ∈ l

private structure Good (t : Nat) (u : Word) (l : List Word) : Prop where
  words : d.Lang u
  size : 2*t ≤ u.length
  cover : d.Cover t u l
  least : ∀ v z, d.Lang v → 2*t ≤ v.length → d.Cover t v z → l.length ≤ z.length

variable {d} {l : List Word}

private theorem good_exists (d : Pair) (t : Nat) : ∃ u l, d.Good t u l := by
  have descend (n : Nat) (v : Word) (k : List Word) (h : d.Lang v) (g : 2*t ≤ v.length)
      (p : d.Cover t v k) (small : k.length ≤ n) : ∃ u l, d.Good t u l := by
    induction n using Nat.strongRecOn generalizing v k with
    | ind n ih =>
      by_cases z : ∃ w r, d.Lang w ∧ 2*t ≤ w.length ∧ d.Cover t w r ∧ r.length < k.length
      · obtain ⟨w,r,hw,gw,pw,rw⟩ := z
        exact ih r.length (by omega) w r hw gw pw (by omega)
      · refine ⟨v,k,h,g,p,fun w r hw gw pw => ?_⟩
        exact Nat.le_of_not_gt (fun rw => z ⟨w,r,hw,gw,pw,rw⟩)
  refine descend d.states.length _ d.states ((d.mem false).repeatWord' (2*t)) ?_
    (fun _ _ hp _ => hp) (by omega)
  rw [repeat_length]
  simpa using Nat.mul_le_mul_left (2*t) (show 1 ≤ (d.letter false).length by simp [letter])

private theorem Good.extend (g : d.Good t u l) (h : d.Lang v) :
    d.Good t (u ++ v) l := by
  refine ⟨g.words.append h,by simp; have := g.size; omega,?_,g.least⟩
  intro p q hp eq
  obtain ⟨z,e⟩ := evolve_extra t g.size v
  rw [e] at eq
  obtain ⟨s,first,_⟩ := (d.parse_append p q).1 eq
  exact g.cover p s hp first

/-- At a minimizing input cut every admissible output parsing has
returned to the boundary. Otherwise choose the next input bit to
invalidate that parsing, producing a strictly smaller cover. -/
private theorem Good.boundary (g : d.Good t u l) {p q : Word} (hp : p ∈ d.states)
    (h : d.parse p (evolve t u) = some q) : q = [] := by
  cases q with
  | nil => rfl
  | cons a q =>
    obtain ⟨c,z,ne,e⟩ := evolve_permutes t u g.size d.rest
    have other : ∃ i, c i ≠ a := by
      by_cases eq : c false = a
      · exact ⟨true,fun he => ne (eq.trans he.symm)⟩
      · exact ⟨false,eq⟩
    obtain ⟨i,hi⟩ := other
    have next := g.extend (d.mem i)
    have better : d.Cover t (u ++ d.letter i) (l.erase p) := by
      intro k r hk hr
      have neq : k ≠ p := by
        rintro rfl
        rw [letter,e] at hr
        obtain ⟨s,hs,rem⟩ := (d.parse_append _ _).1 hr
        rw [h] at hs
        cases hs
        simp [parse,hi] at rem
      exact (List.mem_erase_of_ne neq).2 (next.cover _ _ hk hr)
    have bound := g.least _ _ next.words next.size better
    have pm := g.cover _ _ hp h
    rw [List.length_erase_of_mem pm] at bound
    have := List.length_pos_of_mem pm
    omega

private theorem parse_output
    (inv : Invariant (d.letter false) (d.letter true) t)
    (hu : d.Lang u) (pos : 0 < u.length) :
    ∃ p q, p ∈ d.states ∧ d.parse p (evolve t u) = some q := by
  obtain ⟨a,b,h⟩ := inv _ (periodic_domain pos hu) (0-t) (u.length-2*t)
  have e : segment (run (periodic u pos) t) (0-t) (u.length-2*t) = evolve t u := by
    rw [← evolved_segment,periodic_read]
  rw [e] at h
  obtain ⟨q,h₁,_⟩ := (d.parse_append _ _).1 (d.parse_lang h)
  obtain ⟨p,h₂,h₃⟩ := (d.parse_append _ _).1 h₁
  exact ⟨p,q,d.parse_closed (by simp [states]) h₂,h₃⟩

private theorem Good.copy_letter (g : d.Good t u l)
    (inv : Invariant (d.letter false) (d.letter true) t) (i : Bool) :
    evolve t (u ++ d.letter i) = evolve t u ++ d.letter i := by
  obtain ⟨c,z,ne,e⟩ := evolve_permutes t u g.size d.rest
  have fits (j : Bool) :
      (d.rest (c j)).length ≤ (d.rest j).length ∧
      ((d.rest (c j)).length = (d.rest j).length → d.rest (c j) = z j) := by
    have next := g.extend (d.mem j)
    obtain ⟨p,q,hp,h⟩ := parse_output inv next.words (by simp [letter]; omega)
    have qeq := next.boundary hp h
    subst q
    rw [letter,e] at h
    obtain ⟨s,hs,hr⟩ := (d.parse_append _ _).1 h
    have seq := g.boundary hp hs
    subst s
    have rem : d.parse (d.rest (c j)) (z j) = some [] := hr
    have len := congrArg List.length (e j)
    simp only [evolve_length,List.length_append,List.length_cons] at len
    have hz : (z j).length = (d.rest j).length := by have := g.size; omega
    simpa only [hz] using d.parse_end rem
  have fixed : c i = i := by
    have h₀ := (fits false).1
    have h₁ := (fits true).1
    have h := d.unequal
    cases i <;> cases z₀ : c false <;> cases z₁ : c true <;>
      simp_all only [ne_eq,Bool.false_eq_true,Bool.true_eq_false,not_true_eq_false,
        not_false_eq_true] <;> omega
  have hz := (fits i).2 (by rw [fixed])
  rw [fixed] at hz
  rw [letter,e,fixed,← hz]

private theorem Good.copy (g : d.Good t u l)
    (inv : Invariant (d.letter false) (d.letter true) t) (h : d.Lang v) :
    evolve t (u ++ v) = evolve t u ++ v := by
  induction h generalizing u with
  | nil => simp
  | cons hw _ ih =>
    rcases hw with rfl|rfl
    · rw [← List.append_assoc,ih (g.extend (d.mem false)),g.copy_letter inv,List.append_assoc]
    · rw [← List.append_assoc,ih (g.extend (d.mem true)),g.copy_letter inv,List.append_assoc]

private theorem drop_shift (h : 2*t ≤ u.length) (v : Word) :
    (evolve t u ++ v).drop u.length = v.drop (2*t) := by
  have e := List.drop_append (l₁ := evolve t u) (l₂ := v) (2*t)
  rwa [show (evolve t u).length + 2*t = u.length by simp; omega] at e

private theorem fixed_cat (inv : Invariant (d.letter false) (d.letter true) t)
    (h : d.Lang v) : evolve t v = v.drop (2*t) := by
  obtain ⟨u,l,g⟩ := good_exists d t
  have eq := congrArg (List.drop u.length) (g.copy inv h)
  rwa [evolve_drop,List.drop_left,drop_shift g.size] at eq

private theorem fixed (inv : Invariant (d.letter false) (d.letter true) t)
    (hx : Domain (d.letter false) (d.letter true) x) (j : Int) :
    run x t (j+t) = x j := by
  obtain ⟨l,r,h⟩ := hx (j+↑(2*t:Nat)) (2*t+1)
  rw [List.append_assoc] at h
  have e := congrArg (List.drop l.length) (fixed_cat inv h)
  have commute (s : Word) : (s.drop (2*t)).drop l.length = (s.drop l.length).drop (2*t) := by
    simp [List.drop_drop,Nat.add_comm]
  rw [evolve_drop,List.drop_left,commute,List.drop_left] at e
  obtain ⟨z,he⟩ := evolve_extra t
    (show 2*t ≤ (segment x (j+↑(2*t:Nat)) (2*t+1)).length by simp) r
  rw [he,evolved_segment] at e
  have out := congrArg (fun v : Word => v[0]?) e
  have first : 2*t < (segment x (j+↑(2*t:Nat)) (2*t+1)).length := by simp
  have eq : j+↑(2*t:Nat)-t = j+t := by omega
  simp only [eq,show 2*t+1-2*t=1 by omega,segment,List.cons_append,List.getElem?_cons_zero,
    List.getElem?_drop,Nat.add_zero] at out
  have bit : (segment x (j+↑(2*t:Nat)) (2*t+1) ++ r)[2*t]? = some (x j) := by
    rw [List.getElem?_append_left first,List.getElem?_eq_getElem first,segment_get]
    simp
  exact Option.some.inj (out.trans bit)

end Pair

/-- Moving the shared physical last bit to the beginning of both
words only changes which sites are called boundaries. -/
private theorem rotate (i : Bool) (a b : Word) (x : Row) :
    Domain (i::a) (i::b) x ↔ Domain (a ++ [i]) (b ++ [i]) x := by
  have forward {w} (h : Cat (i::a) (i::b) w) :
      ∃ v, Cat (a ++ [i]) (b ++ [i]) v ∧ w ++ [i] = i::v := by
    induction h with
    | nil => exact ⟨[],.nil,rfl⟩
    | cons hw _ ih =>
      obtain ⟨v,hv,eq⟩ := ih
      rcases hw with rfl|rfl
      · exact ⟨_,Cat.cons (Or.inl rfl) hv,by simp [List.append_assoc,eq]⟩
      · exact ⟨_,Cat.cons (Or.inr rfl) hv,by simp [List.append_assoc,eq]⟩
  have backward {v} (h : Cat (a ++ [i]) (b ++ [i]) v) :
      ∃ w, Cat (i::a) (i::b) w ∧ w ++ [i] = i::v := by
    induction h with
    | nil => exact ⟨[],.nil,rfl⟩
    | cons hw _ ih =>
      obtain ⟨w,hw',eq⟩ := ih
      rcases hw with rfl|rfl
      · exact ⟨_,Cat.cons (Or.inl rfl) hw',by simp [List.append_assoc,eq]⟩
      · exact ⟨_,Cat.cons (Or.inr rfl) hw',by simp [List.append_assoc,eq]⟩
  constructor
  · intro h r n
    obtain ⟨l,s,hs⟩ := h r n
    obtain ⟨v,hv,e⟩ := forward hs
    have hh := Cat.cons (Or.inl rfl) hv
    rw [List.append_assoc,List.singleton_append,← e] at hh
    exact ⟨a++l,s++[i],by simpa only [List.append_assoc] using hh⟩
  · intro h r n
    obtain ⟨l,s,hs⟩ := h r n
    obtain ⟨w,hw,e⟩ := backward hs
    have hh := hw.append (Cat.one (Or.inl rfl))
    rw [show w ++ (i::a) = w ++ [i] ++ a by simp, e] at hh
    exact ⟨i::l,s++a,by simpa only [List.append_assoc,List.cons_append] using hh⟩

private theorem mismatch (u v : Word) (hl : u.length = v.length) (hne : u ≠ v) :
    ∃ (p : Word) (i j : Bool) (l s : Word),
      i ≠ j ∧ u = p ++ i::l ∧ v = p ++ j::s := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons i u ih =>
    cases v with
    | nil => simp at hl
    | cons j v =>
      by_cases he : i = j
      · subst j
        obtain ⟨p,k,m,l,s,h,e,g⟩ := ih v (by simpa using hl)
          (fun eq => hne (by rw [eq]))
        exact ⟨i::p,k,m,l,s,h,by simp [e],by simp [g]⟩
      · exact ⟨[],i,j,u,v,he,rfl,rfl⟩

/-- Rotate until the first mismatch of the two word orders reaches
the end of the physical words. -/
private theorem normalize {p l s : Word} {i j : Bool}
    (ha : 0 < a.length) (hb : 0 < b.length) (hn : a.length ≠ b.length)
    (ne : i ≠ j) (h₁ : a ++ b = p ++ i::l) (h₂ : b ++ a = p ++ j::s) :
    ∃ d : Pair, ∀ x, Domain a b x ↔ Domain (d.letter false) (d.letter true) x := by
  induction p generalizing a b l s with
  | nil =>
    cases a with
    | nil => simp at ha
    | cons f a =>
      cases b with
      | nil => simp at hb
      | cons g b =>
        simp only [List.cons_append,List.nil_append,List.cons.injEq] at h₁ h₂
        have fg : f ≠ g := by rw [h₁.1,h₂.1]; exact ne
        simp only [List.length_cons,Nat.succ.injEq,ne_eq] at hn
        cases f <;> cases g
        · contradiction
        · exact ⟨⟨fun c => if c then b else a,hn⟩,fun _ => Iff.rfl⟩
        · let d : Pair := ⟨fun c => if c then a else b,Ne.symm hn⟩
          have swap {u v w : Word} (h : Cat u v w) : Cat v u w := by
            induction h with
            | nil => exact .nil
            | cons hw _ ih => exact .cons hw.symm ih
          refine ⟨d,fun x => ?_⟩
          change Domain (true::a) (false::b) x ↔ Domain (false::b) (true::a) x
          constructor <;> intro h r n <;> obtain ⟨p,q,hq⟩ := h r n <;>
            exact ⟨p,q,swap hq⟩
        · contradiction
  | cons c p ih =>
    cases a with
    | nil => simp at ha
    | cons f a =>
      cases b with
      | nil => simp at hb
      | cons g b =>
        simp only [List.cons_append,List.cons.injEq] at h₁ h₂
        obtain ⟨rfl,h₁⟩ := h₁
        obtain ⟨rfl,h₂⟩ := h₂
        obtain ⟨d,hd⟩ := ih (a := a ++ [g]) (b := b ++ [g]) (l := l ++ [g]) (s := s ++ [g])
          (by simp) (by simp) (by simpa using hn)
          (by simpa [List.append_assoc] using congrArg (· ++ [g]) h₁)
          (by simpa [List.append_assoc] using congrArg (· ++ [g]) h₂)
        exact ⟨d,fun x => (rotate g a b x).trans (hd x)⟩

/-- Every invariant free concatenation domain on two noncommuting
words of different lengths is a pure rightward wire. The conclusion
specifies the actual physical site, without assuming any particular
decoding or phase choice. -/
theorem wire (hn : a.length ≠ b.length) (nc : a ++ b ≠ b ++ a)
    (inv : Invariant a b t) (hx : Domain a b x) (j : Int) :
    run x t (j+t) = x j := by
  have ha : 0 < a.length := by cases a <;> simp_all
  have hb : 0 < b.length := by cases b <;> simp_all
  obtain ⟨p,i,k,l,s,ne,h₁,h₂⟩ := mismatch (a++b) (b++a) (by simp [Nat.add_comm]) nc
  obtain ⟨d,hd⟩ := normalize ha hb hn ne h₁ h₂
  exact Pair.fixed (d := d) (fun y hy => (hd _).mp (inv y ((hd _).mpr hy))) ((hd _).mp hx) j

end Rule30.Renewal
