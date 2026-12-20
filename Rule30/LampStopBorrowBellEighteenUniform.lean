import Rule30.LampStopBorrowBellEighteenField

/-!
Uniform stock before the stationary register. Each phase on
the period-18 exterior includes a synchronizing 010 within
a 29-site strip. Inverting one tick therefore recovers the
whole chosen exterior beyond the next strip.
-/
namespace Rule30.LampStop.Borrow.Bell.Eighteen
open Carrier (Alike Sync reset)
set_option Elab.async false
set_option maxHeartbeats 27000000
set_option maxRecDepth 12000

private def whereAt (t : Nat) : Nat := (0x2151ae6415e569f4c1b321 >>> (5*t)) % 32

private theorem found : ∀t : Fin 18,let d := whereAt t.val
    d<27 ∧
    (seek key d).1.testBit t.val=false ∧
    (seek key (d+1)).1.testBit t.val=true ∧
    (seek key (d+2)).1.testBit t.val=false := by
  decide +kernel

variable {x : Row} {b : Bool} {t : Nat}

theorem pattern (m t : Nat) :
    ∃i,radius m-26≤i ∧ i≤radius m ∧ Sync (run (board false) t) i := by
  let d := whereAt ((t+2*m)%18)
  obtain ⟨l,u,v,w⟩ := found ⟨(t+2*m)%18,by omega⟩
  have q : d<27 := l
  have h := seeded (b:=false) (x:=board false) (fun _ _=>rfl)
  have e (r : Nat) :
      run (board false) t (radius m-↑r)=(seek key r).1.testBit ((t+2*m)%18) := by
    rw [radius,show port-930*↑m-↑r=port-↑r-930*↑m by omega,copies h _ (by omega)]
    exact (h.traverse r (t+2*m)).1
  refine ⟨radius m-↑d,by omega,by omega,?_⟩
  rw [Sync,show radius m-↑d-1=radius m-↑(d+1:Nat) by omega,
    show radius m-↑d-2=radius m-↑(d+2:Nat) by omega,e,e,e]
  exact ⟨u,v,w⟩

theorem pullback (m t : Nat) (h : Alike (Rule30.step x) (run (board false) (t+1)) (radius m)) :
    Alike x (run (board false) t) (radius (m+1)) := by
  obtain ⟨i,l,u,s⟩ := pattern m (t+1)
  have a : Alike (Rule30.step x) (Rule30.step (run (board false) t)) i := fun j g=>h j (by omega)
  intro r e
  exact reset a s r (by unfold radius at *;omega)

theorem earlier (m t s : Nat)
    (h : Alike (run x t) (run (board false) (s+t)) (radius m)) :
    Alike x (run (board false) s) (radius (m+t)) := by
  induction t generalizing m with
  | zero => exact h
  | succ t ih =>
    rw [show m+(t+1)=m+1+t by omega]
    exact ih _ (pullback m (s+t) h)

def phase (t : Nat) := (18-t%18)%18
def exterior (s : Nat) (i : Int) := run (board false) s (port-(port-i)%8370)

theorem periodic (s : Nat) (i : Int) : exterior s (i-8370)=exterior s i := by
  rw [exterior,exterior,show (port-(i-8370))%8370=(port-i)%8370 by omega]

theorem agrees (s : Nat) (i : Int) (l : i≤port) :
    exterior s i=run (board false) s i := by
  obtain ⟨n,e⟩ : ∃n : Nat,i=port-(port-i)%8370-8370*↑n :=
    ⟨((port-i)/8370).toNat,by omega⟩
  have g (r : Nat) :
      run (board false) s (port-(port-i)%8370-8370*↑r)=run (board false) s (port-(port-i)%8370) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [show port-(port-i)%8370-8370*↑(r+1:Nat)=port-(port-i)%8370-8370*↑r-8370 by omega,
        every (seeded (b:=false) (x:=board false) (fun _ _=>rfl)) _ (by omega)]
      exact ih
  simpa only [←e,exterior] using (g n).symm

theorem uniform (h : Fits (run x t) (board b)) :
    Alike x (exterior (phase t)) (radius t) := by
  have a : Alike (run x t) (run (board false) (phase t+t)) (radius 0) := by
    have g : phase t+t=18*((t+17)/18) := by unfold phase;omega
    intro i l
    have r : i< -17 := by unfold radius port at l;omega
    rw [g,h i (by omega),rolling (b:=false) (x:=board false) (fun _ _=>rfl) _ i (by omega),
      board,board,if_pos r,if_pos r]
  intro i l
  rw [agrees _ i (by unfold radius at l;omega)]
  exact earlier 0 t (phase t) a i (by simpa using l)

theorem sameTail (h : Fits x (header b)) :
    Alike x (exterior 1) (radius 17) := uniform (commit h)

end Rule30.LampStop.Borrow.Bell.Eighteen
