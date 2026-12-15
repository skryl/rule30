import Rule30.CompassBellApertureSevenSoundPortLogicVeto

/-!
Compare the stationary detector to an external reader that follows
only genuine moves. It takes the five appendant lengths as its
fixed parameters and obtains all program bits from the orbit.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Logic
open Rotor.Front.Pair.Compass
open Queue Tower.Sentry
open Fast (Clock)

inductive Reached (c : Clock) : Nat → Nat → Prop where
  | start : Reached c 0 0
  | step {i n d : Nat} : Reached c i n → Binary.Move c [1,1,2,0,2] (c.row n) d →
      Reached c (i+1) (n+d)

def Ended (c : Clock) := ∃i n k,Reached c i n ∧ Binary.parse c 6 (c.row n) k []=true

variable (p a b : Bool) {i n : Nat}

theorem follows (q : Reached (clock p a b) i n) :
    Live p a b i ∧ n=duration p a b i := by
  induction q with
  | start =>
    refine ⟨fun j l=>by omega,?_⟩
    simp [duration,Binary.elapsed,Flare.Focus.Path.state,iterateSource,CTS.initial]
  | @step i u d _ g ih =>
    obtain ⟨h,rfl⟩ := ih
    have z : Live p a b (i+1) := by
      intro k l
      by_cases r : k<i
      · exact h k r
      rw [show k=i by omega]
      exact (rankAt p a b h).2.2.mp ⟨d,g⟩
    obtain ⟨_,v,_,f,e,_⟩ := command p a b z
    exact ⟨z,by rw [(f d).mp g,e]⟩

theorem path (h : Live p a b i) : Reached (clock p a b) i (duration p a b i) := by
  induction i with
  | zero =>
    rw [show duration p a b 0=0 by
      simp [duration,Binary.elapsed,Flare.Focus.Path.state,iterateSource,CTS.initial]]
    exact .start
  | succ j ih =>
    obtain ⟨_,d,_,g,e,_⟩ := command p a b h
    rw [←e]
    exact .step (ih (fun i l=>h i (by omega))) ((g d).mpr rfl)

theorem terminal (e : accepts p a b=true) :
    let c := clock p a b
    let i := index a b
    let n := duration p a b i
    Reached c i n ∧ Binary.parse c 6 (c.row n) i []=true ∧
      (∀d,¬Binary.Move c [1,1,2,0,2] (c.row n) d) ∧
      (∀j u,Reached c j u → j<i → u<n ∧ ∀k, Binary.parse c 6 (c.row u) k []≠true) := by
  intro c i n
  obtain ⟨h,q⟩ := stops p a b e
  have g := rankAt p a b h
  refine ⟨path p a b h,(g.2.1 ..).mpr ⟨rfl,q.symm⟩,
    fun d o=>g.2.2.mp ⟨d,o⟩ q,?_⟩
  intro j u r l
  obtain ⟨y,rfl⟩ := follows p a b r
  refine ⟨Binary.earlier (loaded p a b) (w:=tape a b) rfl h l,?_⟩
  intro k m
  exact h j l (((rankAt p a b y).2.1 k []).mp m).2.symm

theorem pathTest : Ended (clock p a b) ↔ empty p a b := by
  constructor
  · rintro ⟨j,u,k,r,g⟩
    obtain ⟨y,rfl⟩ := follows p a b r
    exact ⟨j,(((rankAt p a b y).2.1 k []).mp g).2.symm⟩
  intro h
  have g := terminal p a b ((decision p a b).mp h)
  exact ⟨_,_,_,g.1,g.2.1⟩

theorem forever (e : accepts p a b=false) (k : Nat) :
    let c := clock p a b
    ∃i n,k≤i ∧ k≤n ∧ Reached c i n ∧
      Binary.parse c 6 (c.row n) i [true]=true ∧
      (source p a b (i+1)).tape=[false,true] ∧
      ∃d,0<d ∧ Binary.Move c [1,1,2,0,2] (c.row n) d := by
  intro c
  have live (j : Nat) : Live p a b j := fun i _=>nonempty p a b e i
  have grows (j : Nat) : j≤duration p a b j := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      have g := earlier p a b (live (j+1)) (Nat.lt_succ_self j)
      unfold time at g
      omega
  obtain ⟨i,h,g,v⟩ := productive p a b e k
  obtain ⟨f,d,z,m,_⟩ := command p a b (live (i+1))
  rw [g] at f
  exact ⟨i,_,h,Nat.le_trans h (grows i),path p a b (live i),f,v,d,z,(m d).mpr rfl⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Logic
