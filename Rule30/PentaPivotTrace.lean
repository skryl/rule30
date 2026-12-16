import Rule30.PentaPivotSeed

namespace Rule30.Penta.Pivot
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Rule30.Two.Feedback.Five (Held packet)
open Packet Stride Plan.Packed Routing Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {s t : Digit} {b c e : Bool} {m n a : Nat}

theorem packetAt (u v : Word) (s : Digit) :
    Has (walk (seed (u++v) s) u.length) 0 8 (packet (eval u s)) := by
  have h := (chain (u:=u) (v:=v) (setup (u++v) s)).data
  intro i l
  rw [h i l,walk,walk,same (n:=u.length) (by simp) (by omega)]

theorem command (u v : Word) (b : Bool) (s : Digit) :
    let x := seed (u++b::v) s
    run x (52*u.length) (-1-21*↑u.length)=b ∧
    run x (52*u.length+13) (-4-21*↑u.length)=flag b (eval u s) ∧
    Has (run x (52*u.length+13)) (-22-21*↑u.length) 19 (key (flag b (eval u s))) := by
  let w := u++b::v
  have h := chain (u:=u) (v:=b::v) (setup w s)
  rw [load] at h
  obtain ⟨a,c,z⟩ := latch h
  rw [position] at c
  have l : u.length+1≤w.length := by simp [w]
  dsimp only
  refine ⟨?_,?_,?_⟩
  · rw [same l (by omega)]
    exact a
  · rw [same l (by omega)]
    exact c
  intro i k
  rw [z i k,position,same l (by omega)]
  congr 1 <;> omega

theorem arrive {w : Word} (l : w.length=11) {s t : Digit} (e : eval w s=t) :
    Has (run (seed w s) 572) (-231) 8 (packet t) := by
  have z := packetAt w [] s
  rw [List.append_nil,l,e] at z
  intro i k
  rw [z i k,walk,show (0:Int)+↑i-21*↑(11:Nat)= -231+↑i by omega]

/-- All 120 permutations have a common size and a physical implementation
for all five inputs. The installed western tape is the same for each. -/
theorem permute (a b c d e : Digit) (h : different a b c d e) :
    let w := lookup a b c d e
    let seen := fun s t : Digit => Has (run (seed w s) 572) (-231) 8 (packet t)
    seen 0 a ∧ seen 1 b ∧ seen 2 c ∧ seen 3 d ∧ seen 4 e := by
  have k := full a b c d e h
  have g := @arrive (lookup a b c d e) (width a b c d e)
  exact ⟨g k.1,g k.2.1,g k.2.2.1,g k.2.2.2.1,g k.2.2.2.2⟩

end Rule30.Penta.Pivot
