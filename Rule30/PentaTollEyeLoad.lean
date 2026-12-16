import Rule30.PentaTollEyeBacklog

/-! At every source instruction boundary all outstanding tokens
can be identified, including for instructions reached after an
arbitrary number of steps of the fixed interpreter. -/
namespace Rule30.Penta.Toll.Eye
open Triad (beginAt)
set_option Elab.async false
variable {Q : Type}

theorem oneInstruction (p : Counter.Program Q) (s : Two.Config Q) :
    ∃m,0<m ∧ ∀t,generation p false (beginAt s) (m+t)=
      generation p false (beginAt (Two.step p s)) t := by
  by_cases a : Two.stopped p s
  · refine ⟨1,by decide,fun t => ?_⟩
    rw [Nat.add_comm,generation,Triad.forever a,Two.step,show p s.pc=.halt from a]
  rcases Triad.instruction a with b|⟨_,_,_,_,b,c,d,e⟩
  · exact ⟨1,by decide,fun t => by rw [Nat.add_comm,further b]⟩
  exact ⟨4,by decide,fun t => by rw [Nat.add_comm,further b,further c,further d,further e]⟩

theorem instructionAt (p : Counter.Program Q) (s : Two.Config Q) (n : Nat) :
    ∃k,n≤k ∧ generation p false (beginAt s) k=beginAt (iterateSource (Two.step p) s n) := by
  induction n generalizing s with
  | zero => exact ⟨0,Nat.le_refl _,rfl⟩
  | succ n ih =>
    obtain ⟨m,l,b⟩ := oneInstruction p s
    obtain ⟨k,j,h⟩ := ih (Two.step p s)
    exact ⟨m+k,by omega,by rw [b,h,iterateSource]⟩

theorem massBound (s : Two.Config Q) :
    2^s.x+2^s.y ≤ 2*(Triad.beginAt s).length := by
  rw [Triad.beginAt,Triad.encoded,List.length_map,Counter.input_length]
  have := (Counter.width false s.x).2
  have := (Counter.width false s.y).2
  omega

variable {u : Station.Driver Q} {x : Row}

theorem Ordered.load (o : Ordered u x) (e : u.fits x) (n : Nat) :
    let s := iterateSource (Two.step u.p) u.s n
    ∃j m,n≤j ∧ received u x j m=beginAt s ∧ Eye.backlog u x j=(beginAt s).length := by
  obtain ⟨k,a,b⟩ := instructionAt u.p u.s n
  obtain ⟨j,m,l,d,g⟩ := o.backlog e k
  rw [b] at d g
  exact ⟨j,m,by omega,d,g⟩

def Grows (u : Station.Driver Q) :=
  ∀k,∃n,k≤n ∧ k≤(iterateSource (Two.step u.p) u.s n).x

theorem Ordered.unbounded (o : Ordered u x) (e : u.fits x) (h : Grows u) (k : Nat) :
    ∃j,k≤j ∧ k<Eye.backlog u x j := by
  obtain ⟨n,a,b⟩ := h (2*k)
  obtain ⟨j,m,l,_,g⟩ := o.load e n
  have r := massBound (iterateSource (Two.step u.p) u.s n)
  have only := Nat.le_trans (Nat.le_add_right _ _) r
  have z := Nat.lt_two_pow_self (n:=(iterateSource (Two.step u.p) u.s n).x)
  exact ⟨j,by omega,by omega⟩

end Rule30.Penta.Toll.Eye
