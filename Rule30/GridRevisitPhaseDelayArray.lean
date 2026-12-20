import Rule30.GridRevisitPhaseDelayJump

/-!
Every pair of instructions writes the first local answer at one
more stationary detector. These stations are 2482 sites apart.
Each needs just the same two 17-cell words. Their first reports
are 7484 ticks apart independently of the initial delay or program.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Scan
open HiddenFollow.Phase
open HiddenTile.Fir (view)
open Ruler (frame)
open Tally (Section mark)
open Unary (Program eval skip)

def site (n : Nat) : Int := -175-2482*↑n
def stamp (k n : Nat) := time k+7484*n
def Stage (x : Row) (j : Int) (k n : Nat) (s : State) (r : Nat) :=
  Bridge.Arrival x (j-9966*↑(k+n:Nat)) (18+64*(k+n)) s r ∧
    Section.sample.On x (j-9966*↑(k+n:Nat)) (18+64*(k+n)) ∧
    r+mark s=stamp k n

variable {x : Row} {j : Int} {v : Program} {k n t r : Nat} {s : State}

theorem Launched.reach (h : Launched x j k v) (n : Nat) :
    ∃s r, Stage x j k n s r := by
  obtain ⟨a,b,e,w,d⟩ := command h (2*(k+n))
  rw [show j-4983*↑(2*(k+n):Nat)=j-9966*↑(k+n:Nat) by omega,
    show 18+32*(2*(k+n))=18+64*(k+n) by omega] at e w
  exact ⟨a,b,e,w,by unfold stamp time;omega⟩

theorem Launched.panel (h : Launched x j k v) (m : Nat) (g : m<2*(k+n))
    (z : Nat) (l : z<3789) (e : z+t+2482*n≤4983*m+4824) :
    frame x t (j+limit m+↑z)=(Unary.body (v m) (31+32*m+(t+2482*n))).testBit z := by
  rw [show 31+32*m+(t+2482*n)=31+32*m+t+34*(73*n) by omega,
    Unary.body,Nat.add_mul_mod_self_left]
  by_cases u : t≤edge k m
  · rw [show j+limit m=j-4983*↑m-1194-3789 by unfold limit;omega]
    exact guard h m u z l
  apply covered h m (by omega)
  unfold horizon edge
  unfold edge at u
  omega

theorem Stage.idle (a : Stage x j k n s r) (h : Launched x j k v)
    (l : t≤r) (b : Nat) (u : b<17) :
    run x t (j+site n+↑b)=dark v (t+2482*n) b := by
  obtain ⟨p,w,q⟩ := a
  let m := (t+2482*n+174-b)/4983
  let c := (t+2482*n+174-b)%4983
  have e : t+2482*n+174=4983*m+c+b := by unfold m c;omega
  have ec : c<4983 := by unfold c;omega
  unfold stamp time at q
  have g : m≤2*(k+n) := by omega
  change _=if c<1194 then (body true (18+32*m+(t+2482*n))).testBit (1193-c)
    else (Unary.body (v m) (18+32*m+(t+2482*n)+13)).testBit (4982-c)
  split
  next z =>
    have f : Unary.Read (frame x t) (j-4983*↑m) (18+32*m+t) := by
      by_cases i : m=2*(k+n)
      · rw [show j-4983*↑m=j-9966*↑(k+n:Nat) by omega,show 18+32*m=18+64*(k+n) by omega]
        exact w.wait (fun r y => p.1 r (by omega))
      obtain ⟨o,v,h1,h2,h3⟩ := command h m
      have f : mark o≤514 := by cases o <;> decide
      exact h2.wait (t:=t) (fun i y => h1.1 i (by omega))
    have y := f (1193-c) (by omega)
    rw [frame,show j-4983*↑m-1194+↑(1193-c:Nat)+↑t=j+site n+↑b by unfold site;omega] at y
    rw [y,body,body,show 18+32*m+(t+2482*n)=18+32*m+t+34*(73*n) by omega,
      Nat.add_mul_mod_self_left]
  next z =>
    have y := h.panel m (n:=n) (by omega) (4982-c) (by omega) (t:=t) (by omega)
    rw [frame,show j+limit m+↑(4982-c:Nat)+↑t=j+site n+↑b by unfold site limit;omega,
      show 31+32*m+(t+2482*n)=18+32*m+(t+2482*n)+13 by omega] at y
    exact y

theorem Launched.no_mark (h : Launched x j k v) (l : t<stamp k n) (d : Bool) :
    ¬Mark (run x t) (j+site n) d := by
  obtain ⟨s,r,a⟩ := h.reach n
  intro y
  by_cases e : t≤r
  · obtain ⟨b,u,z⟩ := mismatch v (t+2482*n) d
    exact z ((a.idle h e b u).symm.trans (y b u))
  obtain ⟨p,w,q⟩ := a
  have z : Unary.Read (frame x r) (j-9966*↑(k+n:Nat)) s.phase := (w.wait p.1).rephase p.2.2
  apply before p.2.1 z (t:=t-r) (by omega) d
  intro i b
  rw [Tap.plane,←Ruler.add,show r+(t-r)=t by omega,view,frame,
    show j-9966*↑(k+n:Nat)-1194+(↑(point (mark s-(t-r)))+↑i)+↑t=j+site n+↑i by
      unfold point site;unfold stamp time at q l;omega]
  exact y i b

theorem Launched.value (h : Launched x j k v) (n : Nat) :
    run x (stamp k n) (j+site n)=eval v true (2*(k+n)) := by
  have r := (h.enter.travel Unary.certified (2*n)).1.raw
  rw [frame,←run_add,Jump.resume,show j-694-4983*↑(2*n:Nat)+519+↑(3742*(2*n):Nat)=
    j+site n by unfold site;omega,show 2*k+2*n=2*(k+n) by omega,
    show time k+3742*(2*n)=stamp k n by unfold stamp;omega] at r
  exact r

theorem Launched.report (h : Launched x j k v) (n : Nat) (d : Bool) :
    Mark (run x (stamp k n)) (j+site n) d ↔ d=eval v true (2*(k+n)) := by
  constructor
  · intro g
    have y := g 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero,h.value,show (pattern d).testBit 0=d by
      cases d <;> decide] at y
    exact y.symm
  intro e
  obtain ⟨s,t,a,b,q⟩ := h.reach n
  have f : Unary.Read (frame x t) (j-9966*↑(k+n:Nat)) s.phase := (b.wait a.1).rephase a.2.2
  have l := (Tap.enter a.2.1 f).raw
  have u := written a.2.1 f
  rw [show Tap.start s+1=mark s by rfl,←Ruler.add,q,
    frame,show j-9966*↑(k+n:Nat)-↑(span true)+519+↑(stamp k n)=j+site n by
      rw [show span true=1194 by rfl];unfold site stamp time;omega,h.value] at l
  rw [←Ruler.add,q,←l,←e] at u
  intro i z
  have g := u i z
  rw [frame,show j-9966*↑(k+n:Nat)-675+↑i+↑(stamp k n)=j+site n+↑i by
    unfold site stamp time;omega] at g
  exact g

end Rule30.Grid.Revisit.PhaseCounter.Delay.Scan
