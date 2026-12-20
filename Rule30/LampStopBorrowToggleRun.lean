import Rule30.LampStopBorrowToggleProgram
import Rule30.LampStopBorrowToggleCompatible

/-! The current bit, every record boundary and a common periodic west
for a stationary hold/toggle register on one ordinary Rule 30 orbit. -/
namespace Rule30.LampStop.Borrow.Toggle
open HiddenTile (Strip)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3600

variable {f : Program} {s : Bool} {x : Row} {n p : Nat}

theorem first (w : Word) (s op : Bool) (h : w.code=(initial s).code) :
    Link (initial false) w (pulse op false 0) (pulse op s 0) := by
  cases s
  · exact identical h.symm
  exact (start_link false op).change rfl h

theorem inner (s op : Bool) (i : Fin 4) (l : i.val<3) :
    Link (pulse op false i) (pulse op s i) (pulse op false (i+1)) (pulse op s (i+1)) := by
  cases s
  · exact identical rfl
  exact within false op i l

theorem aligned (f : Program) (s : Bool) : Aligned (tape f) (record f s) := by
  intro n
  let k := n/4
  have h : n=4*k ∨ n=4*k+1 ∨ n=4*k+2 ∨ n=4*k+3 := by unfold k;omega
  rcases h with a|a|a|a
  · rw [a,tape,record,show 4*k/4=k by omega,show phase (4*k)=0 by apply Fin.ext;change 4*k%4=0;omega]
    exact first _ _ _ (code f s k)
  · rw [a,tape,record,record,show 4*k/4=k by omega,show (4*k+1)/4=k by omega,
      show phase (4*k)=0 by apply Fin.ext;change 4*k%4=0;omega,
      show phase (4*k+1)=1 by apply Fin.ext;change (4*k+1)%4=1;omega]
    exact inner _ _ 0 (by decide)
  · rw [a,tape,record,record,show (4*k+1)/4=k by omega,show (4*k+2)/4=k by omega,
      show phase (4*k+1)=1 by apply Fin.ext;change (4*k+1)%4=1;omega,
      show phase (4*k+2)=2 by apply Fin.ext;change (4*k+2)%4=2;omega]
    exact inner _ _ 1 (by decide)
  · rw [a,tape,record,record,show (4*k+2)/4=k by omega,show (4*k+3)/4=k by omega,
      show phase (4*k+2)=2 by apply Fin.ext;change (4*k+2)%4=2;omega,
      show phase (4*k+3)=3 by apply Fin.ext;change (4*k+3)%4=3;omega]
    exact inner _ _ 2 (by decide)

theorem execute (h : Fits x (board f s)) (n : Nat) :
    Fits (run x (24*n)) (face (record f s n) (stock (tape f) n)) :=
  (aligned f s).run (legal f s) h n

theorem read (h : Fits x (board f s)) (n : Nat) :
    Strip (run x (24*n)) (-23) 24 (record f s n).bits := by
  intro i l
  rw [execute h n _ (by omega)]
  exact face_sites _ _ _ l

theorem register (h : Fits x (board f s)) (k : Nat) :
    run x (96*k) (-19)=value f s k := by
  have u := read h (4*k) 4 (by decide)
  rw [show 24*(4*k)=96*k by omega,raw] at u
  exact u

theorem periodic (l : 0<p) (h : ∀k,n≤k → f (k+p)=f k) :
    ∃b q : Nat,0<q ∧ b+q≤3^(96*(n+p)) ∧
      ∀i : Int,i≤ -48-↑b → ∀s r,board f s (i-↑q)=board f r i := by
  obtain ⟨b,q,a,w,t⟩ := (aligned f false).fixed (legal f false)
    (by omega : 0<4*p) (cycle h)
  rw [show 24*(4*n+4*p)=96*(n+p) by omega] at w
  refine ⟨b,q,a,w,?_⟩
  intro i e s r
  rw [board,board,face,face,if_pos (by omega),if_pos (by omega)]
  exact t i e

end Rule30.LampStop.Borrow.Toggle
