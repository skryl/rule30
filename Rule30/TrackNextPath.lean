import Rule30.TrackNextVertical

namespace Rule30.TrackNext
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State
open TrackCable (Message Wire)
open TrackNative (Impact Corridor hit delay rank)
open TrackStripe (input origin edge depth growing scan EndAt Known learned raw)
open TrackSeed (boundAge levelAt)

theorem flip (u : Word) (a j lag : Nat) (y : Row)
    (v : Rightmost y (run (input u) a) (site u a j)) :
    run y lag (site u (a+lag) j)= !ray u (a+lag) j := by
  have p := (v.after lag).1
  rw [ray,run_add,show site u (a+lag) j=site u a j+↑lag by unfold site;omega]
  exact Bool.eq_not_of_ne p

/-- At the actual early sample, changing a single bit and
keeping the eastern exterior fixed reverses *both* subsequent
literal readings. At all intermediate times the difference has
advanced exactly one site east per tick. -/
theorem path (u : Word) (j : Nat) (b : Bool) (v : Word) :
    let m := delay (depth u (j+1))
    let t := launch j (b::v)+m
    let p := site u t j
    let F := 2^j
    (run (input u) t p == ray u (3*F+m) j)=b ∧
    run (input u) (t+F) (p+↑F)=b ∧
    run (input u) (t+3*F) (p+↑(3*F:Nat))= !b ∧
    ∀y : Row,Rightmost y (run (input u) t) p →
      run y F (p+↑F)= !b ∧ run y (3*F) (p+↑(3*F:Nat))=b := by
  dsimp only
  have q := TrackStripe.dual (u:=u) (b:=b) (v:=v) (j:=j) rfl
  have r := q.1.literal
  have z := q.2.literal
  let a := launch j (b::v)
  let m := delay (depth u (j+1))
  have f (l : Nat) : raw u (a+l) (depth u (j+1))=
      run (input u) (a+m+l) (site u (a+m) j+↑l) := by
    rw [folded,ray,show a+l+delay (depth u (j+1))=a+m+l by unfold m;omega]
    congr 1;unfold site;omega
  rw [f] at r z
  refine ⟨decode u j m b v,r,z,?_⟩
  intro y w
  rw [run_add] at r z
  have g := (w.after (2^j)).1
  have e := (w.after (3*2^j)).1
  rw [r] at g
  rw [z] at e
  exact ⟨Bool.eq_not_of_ne g,by simpa using Bool.eq_not_of_ne e⟩

end Rule30.TrackNext
