import Rule30.FrontProfile

/-!
Change the one low bit at tick 9 or leave its original value.
The two branches have exactly the same leading profile, translated
by 19 sites. This holds at every tick from 1950 onward.
-/
namespace Rule30.Rotor.Front
open Ruler

def source (b : Bool) : Row := fun j => if j= -17 then b else frame start 9 j

def branch (b : Bool) (t : Nat) : Row :=
  if t<9 then frame start t else frame (source b) (t-9)

def offset (b : Bool) : Int := if b then 0 else 19

def date (n r : Nat) := 1950+(390*n+r)

def site (b : Bool) (n r : Nat) := -↑(depth r)-486*(n:Int)+offset b

def launch (b : Bool) := shift (branch b 1950) (offset b)

variable {j : Int} {t n r : Nat}

theorem source_values : source true=frame start 9 ∧
    source false=Fresh.restoreOne start (-17) 9 := by
  have g : frame ground 9 (-17)=false := by rw [ground,iterate_ring];decide +kernel
  have a := Fresh.Demo.received.changed
  rw [g] at a
  have z : frame start 9 (-17)=true := by simpa using a
  constructor
  · funext j
    by_cases e : j= -17
    · rw [e,source,if_pos rfl,z]
    exact if_neg e
  funext j;rw [source,Fresh.restoreOne,g]

theorem original (t : Nat) : branch true t=frame start t := by
  rw [branch]
  split
  · rfl
  rw [source_values.1,← add,show 9+(t-9)=t by omega]

theorem diagnostic (t : Nat) (h : 9≤t) :
    branch false t=Fresh.alternate start (-17) 9 t := by
  rw [branch,if_neg (by omega),source_values.2];rfl

theorem launched (b : Bool) : Live (launch b) := by
  cases b with
  | true =>
    rw [launch,original,offset,if_pos rfl]
    simpa only [show shift (frame start 1950) 0=base by
      funext i;rw [shift,Int.add_zero,base]] using legal
  | false =>
    rw [launch,diagnostic _ (by decide)]
    exact legal_second

theorem continue_at (b : Bool) (s t : Nat) (h : 9≤s) :
    branch b (s+t)=frame (branch b s) t := by
  rw [branch,branch,if_neg (by omega),if_neg (by omega),← add]
  rw [show s+t-9=s-9+t by omega]

theorem left (b : Bool) (n : Nat) (hr : r<390)
    (far : j< -4750+↑(line r)) :
    branch b (date n r) (j-486*n+offset b)=frame base r j := by
  have z := (launched b).corridor n hr far
  rw [launch,move,shift,← continue_at _ _ _ (by decide)] at z
  exact z

theorem background (b : Bool) (n r : Nat) (j : Int) :
    frame ground (date n r) (j-486*n+offset b)=frame ground (1950+r) j := by
  have e : date n r=1950+r+390*n := by unfold date;omega
  cases b
  · rw [offset,if_neg (by decide),phase19,e,reference]
  rw [offset,if_pos rfl,Int.add_zero,e,reference]

theorem front (b : Bool) (n : Nat) (h : r<390) :
    Leftmost (branch b (date n r)) (frame ground (date n r)) (site b n r) := by
  have open_edge : -(depth r:Int)< -4750+↑(line r) := by
    have z := (band h).1
    unfold line;omega
  constructor
  · rw [site,left b n h open_edge,background]
    exact (boundary h).1
  intro i hi
  let j := i+486*n-offset b
  have a : j< -↑(depth r) := by unfold site at hi;unfold j;omega
  rw [show i=j-486*n+offset b by unfold j;omega,left b n h (by omega),background]
  exact (boundary h).2 _ a

theorem positions (n r : Nat) : site false n r=site true n r+19 := by
  simp [site,offset]

theorem step (b : Bool) (n r : Nat) : site b (n+1) r=site b n r-486 := by
  unfold site;omega

theorem speed (b : Bool) (n : Nat) (h : r<390) :
    let d := -(site b n r-offset b)
    let t := ↑(390*n+r:Nat)
    65*2439+81*t-64≤65*d ∧ 65*d≤65*2461+81*t := by
  obtain ⟨a,v,_⟩ := band h
  dsimp only [site]
  omega

def distance (t : Nat) :=
  depth ((t-1950)%390)+486*((t-1950)/390)

theorem current (b : Bool) (h : 1950≤t) :
    Leftmost (branch b t) (frame ground t) (-↑(distance t)+offset b) := by
  have q := front b ((t-1950)/390) (r:=(t-1950)%390) (by omega)
  rw [show date ((t-1950)/390) ((t-1950)%390)=t by unfold date;omega,
    show site b ((t-1950)/390) ((t-1950)%390)= -↑(distance t)+offset b by
      unfold site distance;omega] at q
  exact q

/-- The first changed bit at the left edge is itself a Boolean
reader for the original tick-9 wire. The moving site is the same
for either input. -/
theorem read (b : Bool) (h : 1950≤t) :
    (branch b t (-↑(distance t)) ^^ frame ground t (-↑(distance t)))=b := by
  have a := current b h
  cases b
  · rw [a.2 _ (by simp [offset];omega),Bool.xor_self]
  have e := a.1
  rw [offset,if_pos rfl,Int.add_zero] at e
  exact (show ∀ x y : Bool, x≠y → (x ^^ y)=true by decide) _ _ e

end Rule30.Rotor.Front
