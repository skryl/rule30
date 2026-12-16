import Rule30.ForwardLoomSpindlePins

/-! No alarm occurs during raw input loading. The whole control
afterwards can be chosen independently, including a periodic FIFO
or the NAND decoder. -/
namespace Rule30.ForwardLoom.Spindle.Pins
open HiddenTile
open HiddenTile.Holly (cost)
open HiddenTile.Holly.Home.Nine
open Fir (view)
open Birch (Returns Exterior)

def delay := 61500

variable {x : Row} {s : Slots} {f : Feed} {t u v : Nat}

theorem decode (s : Slots) : state start 0 (entry s) 5=code s := by
  rcases s with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide +kernel

theorem activeLate (q : active (gate f t) (state (gate f) 0 (entry s) t)) : 5≤t := by
  apply Nat.le_of_not_lt
  intro l
  have h : ∀k : Fin 5,cost (start k.val).pre<5 := by decide +kernel
  have e := q.1
  rw [gate,if_pos l] at e
  exact (Nat.ne_of_lt (h ⟨t,l⟩)) e

theorem prepared (f : Feed) (s : Slots) : state (gate f) 0 (entry s) 5=code s := by
  have h (n : Nat) (l : n≤5) : state (gate f) 0 (entry s) n=state start 0 (entry s) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [state,state,ih (by omega),Nat.zero_add,gate,if_pos (by omega)]
  exact (h 5 (by decide)).trans (decode s)

theorem Ready.arrival (g : Ready x f s) : Aligned (run x delay) f 0 (code s) := by
  have h := g.loaded.after 5
  have e : Seven.shifted (gate f) 5=f := by
    funext n
    rw [Seven.shifted,gate,if_neg (by omega),Nat.add_sub_cancel_left]
  rw [prepared,Nat.zero_add,Holly.Home.Nine.orbit,←run_add] at h
  have v := Seven.rebased h
  rw [e] at v
  exact v

theorem Ready.early (g : Ready x f s) (l : t<delay) :
    ¬found x t ∧ ¬detector.fires (run x t) := by
  have a : ¬found x t := by
    intro h
    by_cases u : t<65
    · obtain ⟨k,e⟩ := high (765-t)
      have z := g.loaded.blank 0 k
      have w := h (765-t+k.val) (by omega)
      rw [←run_add] at z
      rw [show t+(765-t+k.val)=65+(period*0+(700+k.val)) by omega,e,z] at w
      contradiction
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt u)
    obtain ⟨m,q,r⟩ := (g.loaded.decode k).mp (by
      intro i b
      rw [←run_add,←Nat.add_assoc]
      exact h i b)
    have := activeLate r
    unfold anchor period at q
    unfold delay at l
    omega
  exact ⟨a,fun v => a (confirmed v)⟩

theorem Ready.periodic (g : Ready x f s) (p : Repeats f u v) :
    ∃a n,0<n ∧ Exterior x a n := by
  have r : Returns (view x (-1)) (delay+period*u) (period*v) := by
    intro j l
    rw [Fir.view_run,Fir.view_run,view,view,Nat.add_assoc,←Nat.mul_add,
      run_add,run_add x]
    have q := (g.arrival.after (u+v)).base (-1+j) (by omega)
    have h := (g.arrival.after u).base (-1+j) (by omega)
    rw [Nat.zero_add,p.same] at q
    rw [Nat.zero_add] at h
    exact q.trans h.symm
  obtain ⟨a,n,q,_,h⟩ := r.exterior (by have := p.1;unfold period;omega)
  refine ⟨a+1,n,q,fun j => ?_⟩
  have u := h j
  rw [view,view] at u
  rw [show (-1:Int)-↑(a+1+j+n)= -1+(-1-↑(a+j+n)) by omega,
    show (-1:Int)-↑(a+1+j)= -1+(-1-↑(a+j)) by omega]
  exact u

end Rule30.ForwardLoom.Spindle.Pins
