import Rule30.Crossing.SecondPulse

/-!
Three global diagnostic masks at successive times. The middle one
changes individual control cells after the complete first snapshot
has formed. The next eight-tick update and the following dispatches
still read the modified data on those same rays.
-/
namespace Rule30.PhaseReader.Memory.Route.Waves
open Packet Plan.Packed Routing Strip
open Switch (Pair tap)
open Double (change)

def patch (x : Row) (r : Int) (f : Nat → Bool) : Nat → Row
  | 0 => x
  | n+1 => tap (patch x r f n) (ray n+r) (f n)

def edit (x : Row) (f : Nat → Pair) (n : Nat) :=
  patch (patch x 0 (fun i => (f i).1) n) 4 (fun i => (f i).2) n

theorem patch_empty (x : Row) (r : Int) (n : Nat) :
    patch x r (fun _ => false) n = x := by
  induction n with
  | zero => rfl
  | succ n ih => funext j;simp [patch,ih,tap]

theorem edit_empty (x : Row) (n : Nat) :
    edit x (fun _ => clean) n = x := by
  simp [edit,clean,patch_empty]

private theorem separate {i j : Nat} (ne : i ≠ j) {r p : Int}
    (lo : -46 ≤ r) (hi : r ≤ 19) (l : 0 ≤ p) (h : p ≤ 12) : ray i+r ≠ ray j+p := by
  rcases Nat.lt_or_gt_of_ne ne with e|e
  · have := apart e;omega
  · have := apart e;omega

variable {x y : Row} {i n : Nat} {p : Int}

private theorem untouched (x : Row) (f : Nat → Bool) (le : n ≤ i)
    {r : Int} (lo : -46 ≤ r) (hi : r ≤ 19) (l : 0 ≤ p) (h : p ≤ 12) :
    patch x p f n (ray i+r) = x (ray i+r) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e := separate (i:=i) (j:=n) (by omega) lo hi l h
    simp [patch,tap,e,ih (by omega)]

theorem at_address (x : Row) (f : Nat → Bool) (le : i ≤ n)
    (r : Int) (lo : -46 ≤ r) (hi : r ≤ 19) (l : 0 ≤ p) (h : p ≤ 12) :
    atSite (patch x p f (n+1)) (ray i) r = tap (atSite x (ray i)) p (f i) r := by
  induction le with
  | refl =>
    simp [atSite,patch,tap,untouched x f (Nat.le_refl _) lo hi l h,
      show ray i+r=ray i+p ↔ r=p by omega]
  | @step n le ih =>
    have e := separate (i:=i) (j:=n+1) (Nat.ne_of_lt (Nat.lt_succ_of_le le)) lo hi l h
    rw [←ih]
    simp [atSite,patch,tap,e]

theorem edit_at (x : Row) (f : Nat → Pair) (le : i ≤ n)
    (r : Int) (lo : -46 ≤ r) (hi : r ≤ 19) :
    atSite (edit x f (n+1)) (ray i) r = change (atSite x (ray i)) (f i).1 (f i).2 r := by
  rw [edit,at_address _ _ le _ lo hi (by decide) (by decide),change,tap,tap,
    at_address _ _ le _ lo hi (by decide) (by decide)]

variable {a d v : Bool}

theorem edit_mark (h : Mark (atSite x (ray i)) a d true v)
    (f : Nat → Pair) (le : i ≤ n) :
    Mark (atSite (edit x f (n+1)) (ray i)) (a ^^ (f i).1) (d ^^ (f i).2) true v := by
  have z := h.edit (f i).1 (f i).2
  constructor
  · intro j hj
    rw [edit_at x f le _ (by change -46 ≤ -(46:Int)+_;omega)
      (by change -(46:Int)+_≤19;change j<46 at hj;omega)]
    exact z.1 j hj
  intro j hj
  rw [edit_at x f le _ (by omega) (by change j<20 at hj;omega)]
  exact z.2 j hj

private theorem pulse_at (x : Row) (f : Nat → Bool) (le : i ≤ n)
    (r : Int) (lo : -46 ≤ r) (hi : r ≤ 19) :
    atSite (patch (front x 3) 12 f (n+1)) (ray i) r =
      pulse (atSite x (ray i)) (f i) r := by
  rw [at_address _ _ le _ lo hi (by decide) (by decide),pulse,Connect.local_eq]

private theorem five (x : Row) (f : Nat → Bool) (le : i ≤ n)
    (r : Int) (lo : -46 ≤ r) (hi : r ≤ 9) :
    atSite (front (patch (front x 3) 12 f (n+1)) 5) (ray i) r =
      received (atSite x (ray i)) (f i) r := by
  rw [←Connect.local_eq,received]
  apply light_cone
  intro j a b
  exact pulse_at x f le j (by omega) (by omega)

theorem finish_at (h : Mark (atSite x (ray i)) a d true v)
    (m : Nat → Bool) (g : Nat → Pair) (le : i ≤ n) :
    let y := patch (front x 3) 12 m (n+1)
    let z := atSite (edit (front y 5) g (n+1)) (ray i)
    let c := a ^^ d ^^ (g i).1
    let e := d ^^ v ^^ m i ^^ (g i).2
    let s := dispatch (a,d) (c,e)
    atSite y (ray i) 12 = (v ^^ m i) ∧ Switch.bank z c e ∧
    Switch.bank (finish z) s.1 s.2 := by
  let y := patch (front x 3) 12 m (n+1)
  let z := atSite (edit (front y 5) g (n+1)) (ray i)
  have cmd : (residual a d).Present z := by
    intro j hj
    rw [show z=atSite (edit (front y 5) g (n+1)) (ray i) from rfl,
      edit_at _ _ le _ (by change -46 ≤ -(46:Int)+_;omega)
        (by change -(46:Int)+_≤19;change j<46 at hj;omega),
      ←Double.same _ _ _ _ (by change -(46:Int)+_<0;change j<46 at hj;omega)]
    rw [show y=patch (front x 3) 12 m (n+1) from rfl,
      five _ _ le _ (by change -46 ≤ -(46:Int)+_;omega)
        (by change -(46:Int)+_≤9;change j<46 at hj;omega)]
    exact h.retained _ j hj
  have q : Switch.bank (atSite (front y 5) (ray i)) (a ^^ d) (d ^^ v ^^ m i) := by
    intro j hj
    rw [show y=patch (front x 3) 12 m (n+1) from rfl,
      five _ _ le _ (by omega) (by omega)]
    exact h.received _ j hj
  have w : Switch.bank z (a ^^ d ^^ (g i).1) (d ^^ v ^^ m i ^^ (g i).2) := by
    intro j hj
    rw [show z=atSite (edit (front y 5) g (n+1)) (ray i) from rfl,
      edit_at _ _ le _ (by omega) (by omega)]
    exact Double.rewrite q _ _ j hj
  exact ⟨(pulse_at x m le 12 (by decide) (by decide)).trans (h.flipped _),w,emit cmd w⟩

theorem concurrent (ls : List Cell) (p : Cell) (rs : List Cell)
    (n : Nat) (le : 4*ls.length ≤ n) (f : Nat → Pair) (m : Nat → Bool) (g : Nat → Pair) :
    let x := array (ls++p::rs)
    let y := edit (front x (sweep n+15)) f (n+1)
    let z := patch (front y 3) 12 m (n+1)
    let w := edit (front z 5) g (n+1)
    let i := 4*ls.length
    let a := p.low ^^ (f i).1
    let d := p.high ^^ (f i).2
    let v := p.control ^^ m i
    let c := a ^^ d ^^ (g i).1
    let e := d ^^ v ^^ (g i).2
    let s := dispatch (a,d) (c,e)
    Switch.bank (atSite y (ray i)) a d ∧ atSite z (ray i) 12 = v ∧
    Switch.bank (atSite w (ray i)) c e ∧
    Switch.bank (atSite (front w 27) (ray i-46)) s.1 s.2 := by
  obtain ⟨as,ps,ha,hb,hc⟩ := unit ls p rs
  have t := (marked (source (ls++p::rs)) as p.load ps n (by omega)).2
  rw [ha,←hb,hc] at t
  have u : Mark (view (array (ls++p::rs)) n (4*ls.length) 15)
      p.low p.high true p.control := by simpa [array,Cell.load] using t
  rw [view] at u
  have b := edit_mark u f le
  obtain ⟨h,q,o⟩ := finish_at b m g le
  have eq (x : Row) (j : Int) :
      atSite (atSite x j) (-46) = atSite x (j-46) := by
    funext r;rw [atSite,atSite,atSite];congr 1;omega
  rw [finish,Connect.local_eq,eq] at o
  rw [Bool.xor_assoc _ p.control (m _)] at q o
  exact ⟨b.packet,h,q,o⟩

end Rule30.PhaseReader.Memory.Route.Waves
