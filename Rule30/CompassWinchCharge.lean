import Rule30.CompassWinchSurvey

/-!
The fourth walker moves by −8 on east steps of the survey, then by
6+B on east steps of the extra search. Its final position cancels the
unknown offset of the installed patch. All velocities are rescaled by
one fixed denominator for the chosen finite program.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Winch

open Queue (launch body budget)
open Pulse (Word)
open CTS (Program)
open ForwardBounce (Desk stage level scale)
open ForwardLocal (Steps rate)
open Trident (Bank Step)

def Probe (d B : Nat) (a : Desk) (u : Bank) (c : Desk) (z : Bank) (j : Nat) (m : Int) :=
  ∃ b v i x, Survey d a u b v j ∧ Step d b v c z i ∧
    Steps (-8) 0 (budget d (b.time-a.time)) x ∧
    Steps (6+B) x (budget d (c.time-b.time)) m

def rank (n : Nat) (r : Word) := level n r+3
def span (d n : Nat) (r : Word) := budget d (8*scale n r)
def age (d n : Nat) (r : Word) := budget d (stage n r)

variable {d n i j B : Nat} {r w l : Word} {a b c : Desk} {u v z : Bank}
  {p : Program} {s t : Int}

theorem Probe.unique (f : Probe d B a u b v i s) (g : Probe d B a u c z j t) :
    b=c ∧ v=z ∧ i=j ∧ s=t := by
  obtain ⟨_,_,_,_,k,q,h,m⟩ := f
  obtain ⟨_,_,_,_,k',q',h',m'⟩ := g
  obtain ⟨rfl,rfl,rfl⟩ := k.unique k'
  obtain ⟨rfl,rfl,rfl⟩ := step_unique q q'
  obtain rfl := h.exact.trans h'.exact.symm
  exact ⟨rfl,rfl,rfl,m.exact.trans m'.exact.symm⟩

theorem duration (n : Nat) (r : Word) : 2^(rank n r)=8*scale n r := by
  rw [rank,scale,Nat.pow_add,show 2^3=8 from rfl,Nat.mul_comm]

theorem cost (d n : Nat) (r : Word) : Trestle.period d (rank n r)=span d n r := by
  rw [Trestle.period,duration,span]

theorem amount (d n : Nat) (r : Word) : budget d 1≤span d n r :=
  ForwardLocal.within _ (by rw [←duration];exact Nat.two_pow_pos _)

theorem appended (d n : Nat) (r l : Word) :
    age d n (r++l)=body l*budget d (scale n r)+age d n r := by
  unfold age stage
  rw [Queue.added,Nat.add_assoc,Nat.mul_comm _ (body l),ForwardDuet.times,rate]
  rfl

theorem large (d n : Nat) (r : Word) (g : l≠[]) :
    4*span d n r≤8*age d n (r++l) := by
  have e : 4≤body l := by
    cases l with
    | nil => contradiction
    | cons => rw [body];omega
  have := Nat.mul_le_mul_right (budget d (scale n r)) e
  rw [appended,span,rate]
  omega


theorem Good.probe (g : Good p w a u) (h : launch 0 w+a.time=stage n r) (l : Word) :
    let d := width p
    let S := span d n r
    ∃ c, Probe d (body l) a u c (settled d (rank n r) c.lag) (min 2 r.length)
          (8*(age d n (r++l):Int)-2*S) ∧
      Ready p w c ∧ launch 0 w+c.time=16*scale n r ∧ c.lag<S ∧ r.length<c.lag := by
  let d := width p
  obtain ⟨b,v,k,z,q⟩ := g.survey h
  have e : ForwardBounce.AtLevel (launch 0 w+b.time) (rank n r) :=
    ⟨0,by rw [q,duration];simp⟩
  obtain ⟨c,f,j,y,o,m⟩ := z.contact e
  rw [cost] at o
  rw [duration] at y
  have t : r.length<c.lag := by unfold rank level Queue.limit at m;omega
  have a' : age d n r+budget d (b.time-a.time)=span d n r := by
    rw [age,span,←q,←h,←ForwardDuet.times,Nat.add_assoc,Nat.add_sub_of_le k.forward]
  refine ⟨c,⟨b,v,_,_,k,f,ForwardLocal.steps _ _ _,?_⟩,j,by omega,o,t⟩
  let x : Int := 0 + (-8)*↑(budget d (b.time-a.time))
  have b' : x+(6+(body l:Int))*↑(budget d (c.time-b.time))=
      8*(age d n (r++l):Int)-2*span d n r := by
    rw [y,Nat.add_sub_cancel_left,rate,appended]
    unfold x
    rw [span,rate] at a' ⊢
    simp only [Int.natCast_add,Int.natCast_mul,Int.add_mul]
    rw [Int.mul_left_comm (body l:Int) ((8:Nat):Int)]
    omega
  rw [←b']
  exact ForwardLocal.steps _ _ _

end Rule30.Rotor.Front.Pair.Compass.Winch
