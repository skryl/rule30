import Rule30.CompassBorrowState

/-!
The port and the signed input encoding agree at every integer rank,
including on all the pages prepared by the inverse sweep. The whole
row evolves into the next encoding under ordinary Rule 30.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Borrow
open Ruler
open Four.Signed (alarm East)

theorem Live.back {x : Row} {u : Port} (a : East x) (g : Live (frame x 64) u.next) :
    Live x u := by
  let y : Row := fun i => u.code.testBit (i-22).toNat
  have h : Live y u := by
    intro i
    rw [show y (22+i)=u.code.testBit (22+↑i-22:Int).toNat from rfl,
      show (22+↑i-22:Int).toNat=i by omega]
  have e : East y := by
    have q : u.code<2^32 := (show ∀ v : Port, v.code<2^32 by apply Port.all;decide +kernel) u
    intro j hj
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le q (Nat.pow_le_pow_right (by decide) (by omega)))
  have back : ∀ j≥22, x j=y j := by
    apply Switch.reverse a e 64
    intro j hj
    obtain ⟨i,rfl⟩ : ∃ i : Nat, j=22+↑i := ⟨(j-22).toNat,by omega⟩
    exact (g i).trans (h.next i).symm
  intro i
  exact (back _ (by omega)).trans (h i)

def Good (x : Row) (s : State) := Live x s.port ∧ second x=s.q

theorem Good.step {x : Row} {s : State} (a : East x) :
    Good (frame x 64) (next s) ↔ Good x s := by
  unfold Good
  rw [State.advance,State.second]
  constructor
  · rintro ⟨g,e⟩
    have h := Live.back a g
    rw [h.second] at e
    exact ⟨h,(show ∀ r t w : Bool, (r ^^ w)=(t ^^ w) → r=t by decide) _ _ _ e⟩
  rintro ⟨h,e⟩
  rw [h.second,e]
  exact ⟨h.next,rfl⟩

theorem page.good (z : Int) : Good (page z) (locate z) := by
  have base : Good (page 0) (locate 0) := by
    rw [page.zero]
    exact ⟨seed.live,seed.second⟩
  have step (k : Int) : Good (page (k+1)) (locate (k+1)) ↔ Good (page k) (locate k) := by
    rw [← next,← locate.next]
    exact Good.step (east _)
  obtain ⟨n,rfl|rfl⟩ : ∃ n : Nat, z=↑n ∨ z= -↑n := ⟨_,Int.natAbs_eq z⟩
  · induction n with
    | zero => exact base
    | succ n ih =>
      rw [show (↑(n+1:Nat):Int)=↑n+1 by omega,step]
      exact ih
  induction n with
  | zero => rw [Int.natCast_zero,Int.neg_zero];exact base
  | succ n ih =>
    apply (step _).mp
    rw [show -(↑(n+1:Nat):Int)+1= -↑n by omega]
    exact ih

def install (s : State) := world (rank s)
def position (s : State) := 64*rank s

def visit (s : State) (n : Nat) : Row := fun j =>
  run (install s) (64*n) (position s+↑(64*n:Nat)+j)

theorem visit.page (s : State) (n : Nat) : visit s n=Borrow.page (rank s+n) := by
  funext j
  rw [visit,install,position,world.at,page.after]
  congr 1
  omega

theorem visit.at (s : State) (n t : Nat) (j : Int) :
    frame (visit s n) t j=run (install s) (64*n+t) (position s+↑(64*n+t:Nat)+j) := by
  rw [visit.page,install,position,world.at,add,page.after]
  congr 1
  omega

theorem active (s : State) (n : Nat) : Good (visit s n) (iterateSource next s n) := by
  rw [visit.page,trajectory]
  exact page.good _

theorem forever (s : State) (n : Nat) :
    run (install s) (64*n)=install (iterateSource next s n) := by
  rw [trajectory,install,install,world.after,locate.rank]

theorem signal (s : State) (t : Nat) :
    alarm.fires (run (install s) t) ↔ position s+t=0 :=
  exact_signal ..

theorem zero (s : State) (n : Nat) :
    alarm.fires (run (install s) (64*n)) ↔ stop (iterateSource next s n) := by
  rw [signal,stop.iff,trajectory,locate.rank,position]
  omega

def sim : Simulation next stop alarm where
  Rel s x := x=install s
  finish := by
    rintro s x rfl h
    exact ⟨0,(signal _ _).mpr (by rw [position,(stop.iff s).mp h];omega)⟩
  advance := by
    rintro s x rfl h
    refine ⟨64,by decide,forever s 1,?_⟩
    intro t ht u
    have p := (signal _ _).mp u
    apply h
    rw [stop.iff]
    unfold position at p
    omega

theorem exact_halt (s : State) : Halts next stop s ↔ alarm.eventually (install s) :=
  sim.correct (show sim.Rel s (install s) from rfl)

theorem outcome (s : State) : alarm.eventually (install s) ↔ 0≤s.b := by
  constructor
  · rintro ⟨t,h⟩
    rw [signal,position,rank] at h
    omega
  intro h
  refine ⟨(-position s).toNat,(signal _ _).mpr ?_⟩
  unfold position rank
  omega

end Rule30.Rotor.Front.Pair.Compass.Borrow
