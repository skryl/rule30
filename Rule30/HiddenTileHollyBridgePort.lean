import Rule30.HiddenTileHollyBridgeFlow

/-! A real third bit enters four live register states. Halfway
through the last leg the incoming older symbol and both earlier
append decisions are present simultaneously at fixed sites. -/
namespace Rule30.HiddenTile.Holly.Home.Bridge
open Recurrent (frame)
open Fir (view)
open Ivy.Fifo (Word)

variable {x y : Row} {i : Value} {f : Map} {a b d : Bool}

theorem split (f : Map) (j n : Nat) (l : j≤n) : ∃ks,plan f n=plan f j++ks := by
  induction n with
  | zero =>
    rw [show j=0 by omega]
    exact ⟨[],(List.append_nil _).symm⟩
  | succ n ih =>
    by_cases h : j=n+1
    · rw [h]
      exact ⟨[],(List.append_nil _).symm⟩
    obtain ⟨ks,t⟩ := ih (by omega)
    rw [plan]
    split
    · exact ⟨ks++_,by rw [t,List.append_assoc]⟩
    exact ⟨ks,t⟩

theorem halfway (g : Packet x (write f y) i) :
    ∃z,Packet (frame x 396) z (stage f 4 i) := by
  obtain ⟨ks,p⟩ := split f 4 8 (by decide)
  rw [write,operations,p,load.add] at g
  have h := Held.step g
  rw [(planned f i (by decide : 4≤8)).1,(planned f i (by decide : 4≤8)).2] at h
  exact ⟨_,h⟩

theorem cell (g : Packet x (turn f y) i) :
    ∃z,Packet (view (run x 64389) 2376) z (stage (control f) 4 (arrive (label i))) := by
  have u : Flight x 5752 i f y := ⟨by decide,g⟩
  have v := halfway (f:=control f) (y:=y) u.read
  have w : frame (view (run x (1721+10*5752)) (↑(5752:Nat)-1000)) 396=
      view (run x 64389) 2376 := by
    funext j
    rw [frame,Fir.view_run,←run_add,view,view]
    congr 1 <;> omega
  rwa [w] at v

set_option maxHeartbeats 3000000 in
theorem arriveAll (a b d : Bool) :
    stage (control (hold d)) 4 (arrive (label (packedPair a b)))=codeValue [d,b,a] := by
  decide +revert +kernel

theorem window (g : Packet x (turn (hold d) y) (packedPair a b)) :
    run x 64389 2380=d ∧ run x 64389 2382=b ∧ run x 64389 2383=a := by
  obtain ⟨z,l⟩ := cell (f:=hold d) (y:=y) g
  rw [arriveAll] at l
  have q := l.cells
  have r : (codeValue [d,b,a]).val.testBit 2=d ∧ (codeValue [d,b,a]).val.testBit 1=b ∧
      (codeValue [d,b,a]).val.testBit 0=a := by
    exact (by decide : ∀d b a : Bool,(codeValue [d,b,a]).val.testBit 2=d ∧
      (codeValue [d,b,a]).val.testBit 1=b ∧ (codeValue [d,b,a]).val.testBit 0=a) _ _ _
  rw [r.1,r.2.1,r.2.2] at q
  exact q

theorem zero (g : Packet x y i) : x 2=false := by
  have l : 2<width (Holly.entry i) ∧ (data (Holly.entry i)).testBit 2=false :=
    (by decide : ∀i : Value,2<width (Holly.entry i) ∧ (data (Holly.entry i)).testBit 2=false) _
  exact (g.word 2 l.1).symm.trans l.2

end Rule30.HiddenTile.Holly.Home.Bridge
