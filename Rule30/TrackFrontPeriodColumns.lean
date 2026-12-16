import Rule30.TrackFrontPeriodWidth

namespace Rule30.TrackFront.Period
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Spot)
open Coupler.Wicket.Compact (Loop)
set_option maxRecDepth 4096
set_option Elab.async false
set_option maxHeartbeats 450000

/-! Eventual periodicity of two adjacent traces recovers a
whole periodic half-row. On an infinite quiet continuation the
periods cannot stay bounded by a constant across all sites. -/

open Coupler.Wicket (Ready Low)
open Coupler.Wicket.Compact (Forever finiteCriterion fromChart)

def Repeats (x : Row) (i : Int) (p : Nat) :=
  ∀t,run x (t+p) i=run x t i

variable {x : Row} {q a i : Int} {p k : Nat}

theorem west (h : Repeats x i p) (g : Repeats x (i+1) p) :
    Repeats x (i-1) p := by
  intro t
  have u := h (t+1)
  rw [show t+1+p=t+p+1 by omega,run,run,step,step,h t,g t] at u
  exact (show ∀a b c d : Bool,localRule a c d=localRule b c d → a=b
    by decide) _ _ _ _ u

theorem reaches (h : Repeats x i p) (g : Repeats x (i+1) p) (n : Nat) :
    Repeats x (i-↑n) p := by
  induction n generalizing i with
  | zero => simpa using h
  | succ n ih =>
    rw [show i-↑(n+1:Nat)=i-1-↑n by omega]
    exact ih (west h g) (by simpa using h)

theorem columns (s : Spot x q a) (u : 0<p)
    (h : Repeats x i p) (g : Repeats x (i+1) p) :
    i-a+144≤↑(room p).1 := by
  have c : Cycle (run x) (i+2) p := by
    refine ⟨u,fun _ _ _ _ => rfl,?_⟩
    intro j l
    by_cases d : j=i+1
    · rw [d];simpa only [Nat.zero_add] using g 0
    have y := reaches h g (i-j).toNat 0
    rw [show i-↑(i-j).toNat=j by omega,Nat.zero_add] at y
    exact y
  have e := cap c s
  omega

theorem shifted {T : Nat} (v : Repeats (run x T) i p) (t:Nat) (l:T≤t) :
    Repeats (run x t) i p := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [run_add]
  intro j
  simpa only [←run_add,Nat.add_assoc] using v (m+j)

theorem eventual {T : Nat} (g:Ready x a) (h:∀k,¬Low x a k) (s:0<p)
    (u : Repeats (run x T) i p) (v : Repeats (run x T) (i+1) p) :
    i-a+144≤↑(room p).1 :=
  columns (Coupler.Wicket.spot (Coupler.Wicket.before g (k:=T) (fun j _=>h j)).1) s
    (shifted u (11*T) (by omega)) (shifted v (11*T) (by omega))

theorem mono {j k : Nat} (h:j≤k) : (room j).1≤(room k).1 := by
  obtain ⟨d,rfl⟩:= Nat.exists_eq_add_of_le h
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ,room]
    dsimp
    omega

theorem growing (v : Forever a) (k:Nat) : ∃n m r,k<m ∧ Loop r a n m := by
  let n:= (room (11*k)).1+6
  obtain ⟨m,_,w,g⟩:=(finiteCriterion a).mp v n (by unfold n;omega)
  have h:=fromChart g
  refine ⟨n,m,_,?_,h⟩
  have u:=width h
  apply Nat.lt_of_not_ge
  intro d
  have y:=mono (j:=11*m) (k:=11*k) (by omega)
  unfold n at u
  omega

end Rule30.TrackFront.Period
