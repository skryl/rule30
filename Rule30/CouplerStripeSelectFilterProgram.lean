import Rule30.CouplerStripeSelectFilterExit

/-! A common effective boundary throughout any finite program. The passive word can be installed before either live input is chosen. -/
namespace Rule30.WriteChain.Select.Filter
open Switch.Register (right Shared)
open Latch (Inlet Carry State Op)
open Return (Lower)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

def ticks (xs : List Op) (d : Nat) := 66*xs.length+leave d

def feed (xs : List Op) (d : Nat) (s : State) := Latch.seed (tray d) (entry d) xs s

def program (x : Row) (xs : List Op) (d : Nat) (s : State) :=
  Latch.Has x (tray d) (entry d) xs s

theorem positive (d : Nat) : 128<entry d := by unfold entry;omega

theorem start (xs : List Op) (d : Nat) (s : State) :
    program (feed xs d s) xs d s :=
  Latch.loaded (tray d) (entry d) xs s (by have h := positive d;omega)

variable {x y : Row} {d : Nat} {s v : State} {xs : List Op}

theorem transfer (p : program x xs d s) (l : d<4) :
    let z := Latch.result xs s
    right x (ticks xs d) 1=z.1 ∧ right x (ticks xs d) 2=false ∧
      right x (ticks xs d) 3=z.2 := by
  have h := Latch.route xs [] s (i:=entry d)
    (by unfold entry;omega) (x:=x) (y:=tray d) (by rw [List.append_nil];exact p)
  rw [Latch.Has,Latch.tape,Latch.pos] at h
  simp only [List.length_nil,Int.natCast_zero,Int.mul_zero,Int.add_zero] at h
  rw [ticks,Switch.Register.add]
  exact arrived h l

theorem safe (p : program x xs d s) (q : program y xs d v)
    (l : d<4) (t : Nat) (h : t<ticks xs d) :
    trace x t=trace y t := by
  induction xs generalizing x y s v t with
  | nil =>
    simp only [program,Latch.Has,Latch.tape,Latch.pos,List.length_nil,Int.natCast_zero,
      Int.mul_zero,Int.add_zero] at p q
    exact commonExit p q l t (by simpa [ticks] using h)
  | cons a xs ih =>
    by_cases e : t<66
    · have g (j : Int) (u : 0≤j) (k : j≤2) : right x t j=right y t j := by
        have b : j+2*↑t<Latch.pos (entry d) (a::xs) := by
          rw [Latch.pos,List.length_cons]
          unfold entry
          omega
        exact (Code.cone p.lower _ _ u b).trans (Code.cone q.lower _ _ u b).symm
      rw [trace,trace,g 1 (by decide) (by decide),g 2 (by decide) (by decide)]
    have b : 0≤entry d := by unfold entry;omega
    obtain ⟨u,rfl⟩ : ∃u,t=66+u := ⟨t-66,by omega⟩
    have z := ih (s:=Latch.act a s) (v:=Latch.act a v)
      (x:=right x 66) (y:=right y 66) (Latch.step p b).1 (Latch.step q b).1 u
      (by unfold ticks at *;rw [List.length_cons] at h;omega)
    rw [trace,trace,Switch.Register.add,Switch.Register.add]
    exact z

end Rule30.WriteChain.Select.Filter
