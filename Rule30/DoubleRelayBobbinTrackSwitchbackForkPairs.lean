import Rule30.DoubleRelayBobbinTrackSwitchbackForkClock

/-! A single stationary column announces the chosen physical pin,
then repeats the fresh bit with the next announcement. No listener
needs the schedule or a count of the intervening silent steps. -/
namespace Rule30.TrackChime.Switchback.Fork
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready code)
open Routing.Op (LeftEq)
open Beacon.Long (test)
set_option Elab.async false
set_option maxHeartbeats 1500000
open ForwardLoom.B75.Diagonal (plate cut6 branch6 read6)
open Fir (view)
open Packet (Has)
open HiddenTile.Holly.Home.Sixteen (span)
open Beacon (Blank)
open Beacon.Long (Frame)
open ForwardLoom.B75.Diagonal (cut5 branch5 read5)
variable {x y : Row} {b : Bool} {i : Nibble} {n m : Nat}

def start (v : Bool) : Nat := if v then 21072 else 62859
def distance (v : Bool) : Nat := if v then 20954 else 22122
def lead (v : Bool) : Nat := if v then 74796 else 32987
def Heard (d : Bool) (x : Row) (t : Nat) (v : Bool) :=
  mark d x t ∧ mark d x (t+distance v)
def NextPair (d : Bool) (x : Row) (t u : Nat) (v : Bool) :=
  t<u ∧ Heard d x u v ∧ ∀k z,t<k → k<u → ¬Heard d x k z
def sampleAt (x : Row) (t : Nat) (v : Bool) := run x (t+lead v) (site v)
def date (w : Waits) (j : Nat) (x : Row) (b : Bool) (n : Nat) :=
  anchor w j b n+start (value w j x b n)

variable {w : Waits} {j t u : Nat} {d v r : Bool}

theorem ahead (v : Bool) : start v+lead v=due v ∧ distance v+6743+4122≤lead v :=
  by decide +revert

theorem range (v : Bool) (a : pair v t) : 21072≤t ∧ t≤84981 := by
  unfold pair at a; split at a <;> omega

theorem identify (a : Open w j x b) (d : Bool) (t : Nat) (v : Bool) :
    Heard d x t v ↔ ∃n,t=date w j x b n ∧ value w j x b n=v := by
  rw [Heard,detect a,detect a]
  constructor
  · rintro ⟨⟨n,u,h,g⟩,⟨m,z,k,f⟩⟩
    have p := range _ g
    have q := range _ f
    have l : distance v≤22122 := by cases v <;> decide
    have e : m=n := by
      by_cases r : n<m
      · have := farther w j b r;omega
      by_cases r : m<n
      · have := farther w j b r;omega
      omega
    subst m
    refine ⟨n,?_⟩
    unfold date
    cases y : value w j x b n <;> cases v <;>
      simp [pair,start,distance,y] at g f k ⊢ <;> omega
  rintro ⟨n,rfl,rfl⟩
  let z := value w j x b n
  have p : pair z (start z) ∧ pair z (start z+distance z) := by
    unfold pair; cases z <;> decide
  exact ⟨⟨n,_,rfl,p.1⟩,⟨n,_,Nat.add_assoc ..,p.2⟩⟩

theorem later (w : Waits) (j : Nat) (x : Row) (b : Bool) (s : n<m) :
    date w j x b n+82412≤date w j x b m := by
  have := farther w j b s
  have q : ∀v,21072≤start v ∧ start v≤62859 := by decide
  have := q (value w j x b n)
  have := q (value w j x b m)
  unfold date
  omega

theorem following (a : Open w j x b) (d : Bool) (n : Nat) :
    NextPair d x (date w j x b n) (date w j x b (n+1)) (value w j x b (n+1)) := by
  refine ⟨?_,(identify a _ _ _).mpr ⟨_,rfl,rfl⟩,?_⟩
  · have := later w j x b (show n<n+1 by omega);omega
  intro k z l h g
  obtain ⟨m,rfl,_⟩ := (identify a d _ _).mp g
  by_cases e : m<n
  · have := later w j x b e;omega
  by_cases f : n+1<m
  · have := later w j x b f;omega
  rcases (show m=n ∨ m=n+1 by omega) with rfl|rfl <;> omega

theorem queryTime (w : Waits) (j : Nat) (x : Row) (b : Bool) (n : Nat) :
    date w j x b n+lead (value w j x b n)=time w j x b n := by
  rw [date,time,Nat.add_assoc,(ahead _).1]

/-- The observed pair schedules a live sample. The next physical pair
reports precisely that bit, even with arbitrary gaps. -/
theorem echo (a : Open w j x b) (h : Heard d x t v) :
    (∃i,Open w i (run x (t+lead v)) v) ∧
      ∃u,NextPair d x t u (sampleAt x t v) := by
  obtain ⟨n,rfl,rfl⟩ := (identify a _ _ _).mp h
  rw [sampleAt,queryTime]
  refine ⟨⟨_,contactAt a n⟩,⟨date w j x b (n+1),?_⟩⟩
  have p := following a d n
  rw [choice] at p
  exact p

theorem decoded (a : Open w j x b) (h : Heard d x t v)
    (g : NextPair d x t u r) : r=sampleAt x t v := by
  obtain ⟨s,p⟩ := (echo a h).2
  have e : s=u := by
    by_cases l : s<u
    · exact False.elim (g.2.2 _ _ p.1 l p.2.1)
    by_cases l : u<s
    · exact False.elim (p.2.2 _ _ g.1 l g.2.1)
    omega
  subst s
  obtain ⟨i,l,rfl⟩ := (identify a _ _ _).mp g.2.1
  obtain ⟨k,f,z⟩ := (identify a _ _ _).mp p.2.1
  by_cases m : i<k
  · have := later w j x b m;omega
  by_cases m : k<i
  · have := later w j x b m;omega
  exact (show i=k by omega) ▸ z

end Rule30.TrackChime.Switchback.Fork
