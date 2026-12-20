import Rule30.LampStopBorrowToggleWriteRun

/-!
An ordinary orbit performs both logical stages at fixed sites.
Two independent command fields control a retained bit and a fresh
payload. A reset coalesces both possible incoming register states on
the entire western half-line before the payload is applied.
-/
namespace Rule30.LampStop.Borrow.Toggle.Write
open HiddenTile.Restart (rewind under)
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

variable {f : Input} {s : Bool} {x : Row}

def tap (a : Word × Word) := rewind a.1.clock 0 24 (Pair.raw a.2)

theorem western (h : Fits x (load f s)) (n i : Nat) (l : i<24) :
    run x (24*n) (-24-↑i)=tap (deck f n) i := by
  rw [execute h n _ (by omega),face,if_pos (by omega),ready (deck f) n _ (by omega),
    prepare,plant,if_pos (by omega),under,
    show (1-↑(24:Nat)-(-24-↑i)-1:Int).toNat=i by omega,tap]
  exact HiddenTile.Birch.sameRewind _ _ _ _ (fun k u => Pair.matchesRaw (face_sites _ _) k (by omega))

private theorem literal : ∀r d : Bool,
    tap (operation ⟨r,d⟩ 1) 9=r ∧ tap (operation ⟨r,d⟩ 2) 1=d := by decide +kernel

theorem controls (h : Fits x (load f s)) (n : Nat) :
    run x (96*n+24) (-33)=(f n).reset ∧
    run x (96*n+48) (-25)=(f n).data := by
  have a := western h (4*n+1) 9 (by decide)
  have b := western h (4*n+2) 1 (by decide)
  rw [deck,show (4*n+1)/4=n by omega,
    show phase (4*n+1)=1 by apply Fin.ext;change (4*n+1)%4=1;omega,
    show 24*(4*n+1)=96*n+24 by omega] at a
  rw [deck,show (4*n+2)/4=n by omega,
    show phase (4*n+2)=2 by apply Fin.ext;change (4*n+2)%4=2;omega,
    show 24*(4*n+2)=96*n+48 by omega] at b
  exact ⟨a.trans (literal _ _).1,b.trans (literal _ _).2⟩

theorem retained (h : Fits x (load f s)) (n : Nat) :
    run x (96*n+24) (-3)=value f s n ∧
    run x (96*n+48) (-10)=(value f s n && !(f n).reset) := by
  have a := read h (4*n+1) 20 (by decide)
  have b := read h (4*n+2) 13 (by decide)
  rw [show 24*(4*n+1)=96*n+24 by omega,show record f s (4*n+1)=_ from segment f s n 0] at a
  rw [show 24*(4*n+2)=96*n+48 by omega,show record f s (4*n+2)=_ from segment f s n 1] at b
  have q : ∀r d t : Bool,(part ⟨r,d⟩ t 0).bits.testBit 20=t ∧
      (part ⟨r,d⟩ t 1).bits.testBit 13=(t && !r) := by decide +kernel
  exact ⟨a.trans (q _ _ _).1,b.trans (q _ _ _).2⟩

theorem physical (h : Fits x (load f s)) (n : Nat) :
    let a := run x (96*n+24)
    let b := run x (96*n+48)
    run x (96*n) (-19)=a (-3) ∧
    b (-10)=(a (-3) && !a (-33)) ∧
    run x (96*n+96) (-19)=(b (-10) ^^ b (-25)) := by
  dsimp only
  obtain ⟨e,g⟩ := controls h n
  obtain ⟨u,v⟩ := retained h n
  rw [register h n,e,g,u,v,show 96*n+96=96*(n+1) by omega,register h,value,Cmd.apply]
  exact ⟨rfl,rfl,rfl⟩

theorem reset (h : Fits x (load f s)) (n : Nat) (r : (f n).reset=true) (u : Bool) :
    Fits (run x (96*n+48)) (run (load f u) (96*n+48)) := by
  have g : Fits (load f u) (load f u) := fun _ _ => rfl
  have m (t : Bool) : record f t (4*n+2)=erased := by
    rw [show record f t (4*n+2)=_ from segment f t n 1,part,if_pos r]
  intro i l
  rw [show 96*n+48=24*(4*n+2) by omega,execute h _ _ l,execute g _ _ l,m,m]

end Rule30.LampStop.Borrow.Toggle.Write
