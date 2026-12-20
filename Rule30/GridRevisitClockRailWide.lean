import Rule30.GridRevisitClockRailWatch

/-!
A stationary receiver for launches at any range, any launch tick,
either speed and any delay. Its 218 placements of the same word fit
in a single fixed window from −773 to 0. There is no timing filter.
-/
namespace Rule30.Grid.Revisit.ClockRail.Wide
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
set_option Elab.async false
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000

variable {s n d i k t r q : Nat} {y : Row} {b : Bool}

def atPort (q : Nat) (y : Row) := ∀u : Nat,u<557 → y (-↑q-↑u)=face u
def rings (y : Row) := ∃q : Nat,q<218 ∧ atPort q y

theorem original (y : Row) : atPort 0 y ↔ detector.fires y := by
  simp only [fires,atPort,Int.natCast_zero,show -(0:Int)=0 by rfl,Int.zero_sub]

theorem localize {z : Row} (h : ∀j,-773≤j → j≤0 → y j=z j) (e : rings y) : rings z := by
  obtain ⟨q,l,v⟩ := e
  exact ⟨q,l,fun u g => (h _ (by omega) (by omega)).symm.trans (v u g)⟩

theorem inspect (y : Row) (j t q : Nat) (l : t≤j+q) :
    atPort q (Rule30.run y t) ↔ Mark (steps (snapshot y j) t) (j+t+q) := by
  have e (u : Nat) : steps (snapshot y j) t (j+t+q+u)=Rule30.run y t (-↑q-↑u) := by
    rw [view _ _ _ _ (by omega),show ↑j+↑t-↑(j+t+q+u:Nat)= -(↑q:Int)-↑u by omega]
  simp only [atPort,Mark,e]

theorem quiet (h : drop (snapshot y s) n=idle i) (d : Nat) (l : n+d≤s) :
    ¬rings (Rule30.run y d) := by
  rintro ⟨q,_,p⟩
  exact ClockRail.quiet h d _ (by omega : n+2*d≤s+d+q) ((inspect _ s _ _ (by omega)).mp p)

theorem aligned (h : Post (steps (snapshot y (s+r)) d) (r+n) i b)
    (l : n≤s+d) (w : d+date i b k≤s+r+q)
    (e : s+d+date i b k+q+1=n+713*k) :
    atPort q (Rule30.run y (d+date i b k)) := by
  have a : Fits i b k := by unfold Fits;omega
  rw [inspect _ (s+r) _ _ w,steps_add,
    show s+r+(d+date i b k)+q=home (r+n) i b k+date i b k by unfold home;omega]
  exact h.arrive a

def count (s n d i : Nat) (b : Bool) :=
  (s+d+15*i-n)/(713-speed b)+1

def port (s n d i : Nat) (b : Bool) :=
  (713-speed b-1)-(s+d+15*i-n)%(713-speed b)

theorem placement (s n d i : Nat) (b : Bool) (h : n≤s+d) :
    port s n d i b<218 ∧
    s+d+date i b (count s n d i b)+port s n d i b+1=n+713*count s n d i b := by
  cases b <;> simp only [count,port,date,speed,if_true,if_false,Bool.false_eq_true] <;> omega

theorem launch (h : Launch y s n d i b) (l : n≤s+d) :
    rings (Rule30.run y (d+date i b (count s n d i b))) := by
  obtain ⟨g,e⟩ := placement s n d i b l
  exact ⟨_,g,aligned (h.openEast (d+date i b (count s n d i b))) l (by omega) e⟩

theorem idle_silent (j : Int) (t : Nat) :
    ¬rings (fun u => Rule30.run blank t (u+j)) := by
  rintro ⟨q,_,h⟩
  apply miss (t:=t) (r:=((↑t+↑q-j)%713).toNat)
  intro u l
  have a := h u l
  dsimp only at a
  rw [blank_run,idle,show (↑t-(-↑q-↑u+j))%713=((↑t+↑q-j)%713+↑u)%713 by omega] at a
  rwa [show (((↑t+↑q-j)%713+↑u)%713).toNat%713=(((↑t+↑q-j)%713).toNat+u)%713 by omega] at a

end Rule30.Grid.Revisit.ClockRail.Wide
