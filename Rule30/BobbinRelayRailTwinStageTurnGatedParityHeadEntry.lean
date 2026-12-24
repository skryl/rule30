import Rule30.BobbinRelayRailTwinStageTurnGatedParityHeadStock

/-!
The single-program and two-count receivers are already under observation at tick zero.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Head
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def aperture := [43,44,45,42,41,42,43,44,43,44,45,46,47,48,49,46,43,44,45,42,41,42,43,42,43,40,39,40]
def single := [43,40,39,40]

variable {x : Tape} {n N B i j : Nat} {a b c : Bool} {f : Program}

theorem compact (l : 2≤n) (e : drop x n=raw)
    (d : trace (steps x 4) n 4=pulse.take 4) : Covered x n false 4 := by
  let w : Nat := 0x15555555555555555555558d0faf203d5
  have y : ∀i : Fin 130,raw i.val=w.testBit i.val := by decide +kernel
  have v : Future x n (pulse.take 4).reverse := by
    rw [Future,List.length_reverse,List.reverse_reverse]
    exact d
  change Covered x n false single.length
  apply known (w:=w) (a:=(pulse.take 4).reverse) l (by decide)
  · rw [e]
    exact outside _ _
  · rw [e]
    exact fun i h => y ⟨i,h⟩
  · exact v
  decide +kernel

theorem double (r : Reread.Ready x n (B+i) j a (Recovery.stock c)) :
    Covered x (n+1315) false 28 := by
  let w : Nat := 0x1555555555555555555555f68c349eae1
  have y : ∀i : Fin 130,Recovery.left i.val=w.testBit i.val := by decide +kernel
  obtain ⟨h,d⟩ := r.across
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le (charged j)
  have v : At (steps x 28) (n+1315) (train pulse (residual (j != 0) c) (rearCount j)) :=
    h.backward
  rw [e,Nat.add_comm 2 m] at v
  have u : At (steps x 28) (n+1315) Double.phase :=
    (At.take (a:=Double.phase) (b:=pulse.drop 13++train pulse (residual (j != 0) c) m) v).1
  have t : Future x (n+1315) Double.phase.reverse := by
    rw [Future,List.length_reverse,List.reverse_reverse]
    exact u
  have z := peel u (load.trans d.symm)
  change drop (passes (steps x 28) 28) _=Recovery.left at z
  rw [reverse_cancel] at z
  change Covered x (n+1315) false aperture.length
  apply known (w:=w) (a:=Double.phase.reverse) (by omega) (by decide)
  · rw [z]
    exact outside _ _
  · rw [z]
    exact fun i h => y ⟨i,h⟩
  · exact t
  decide +kernel

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Head
