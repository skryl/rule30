import Rule30.WatchVaultRun
import Rule30.WatchVaultFrame

/-!
At the beginning and end of the instruction the front pair is
exactly 01. Changes to the memory bit determine the AND and NAND
cells of a following instruction.
-/
namespace Rule30.Watched.Control.Motion.Vault

open Store FeedRail

def Record (z : Row) (c : Cmd) (b : Bool) :=
  let k := c.increments
  let u := frame z (30*k) (12*k)
  let a := frame z (30*k+224) (12*k+72)
  let d := frame z (30*k+374) (12*k+132)
  let y := frame z c.ticks c.span
  Stored z b ∧
  (∀ i≤k, Pair (frame z (30*i) (12*i)) (rotate i 2)) ∧
  u 4=false ∧ u 36=c.arg ∧
  a 4=false ∧ a 36=(z 47 && u 36) ∧
  d 4=true ∧ d 36=a 36 ∧
  Stored y (!d 36)

theorem record {x : Nat} {s : Slot} (h : s.pattern.has x) (c : Cmd) (p : Rail) :
    Record (source c.code p x) c s.bit := by
  let z := source c.code p x
  have stored : Stored z s.bit := visible h _ _
  have rolls := count (s.front h) c p
  have args := rolls c.increments (Nat.le_refl _)
  have m := mask_pair c
  have u : frame z (30*c.increments) (12*c.increments) 4=false :=
    args.1.trans m.1
  have v : frame z (30*c.increments) (12*c.increments) 36=c.arg :=
    args.2.trans m.2
  have a := c.read s h
  have e : frame z (30*c.increments+224) (12*c.increments+72) =
      source (carry++stroke) p (result c.first x) := by
    unfold z
    rw [c.layout.1,←c.parts.1,←c.parts.2.1,through a.1]
  have k := measured a.2.1 (compile (carry++stroke) p)
  have g := c.expose s h
  have f : frame z (30*c.increments+374) (12*c.increments+132) =
      source stroke p (result c.second x) := by
    unfold z
    rw [c.layout.2,←c.parts.2.2.1,←c.parts.2.2.2,through g.1]
  have l := (c.get s).shown g.2 (compile stroke p)
  have y := c.execute s h
  have w : frame z c.ticks c.span=build p (result c.code x) := by
    rw [←c.size.1,←c.size.2]
    exact depart y.1 p
  have o := (c.next s).stored y.2 p
  change Record z c s.bit
  refine ⟨stored,rolls,u,v,?_,?_,?_,?_,?_⟩
  · rw [e]; exact k.1
  · rw [e,stored.2.2,v];exact k.2
  · rw [f];exact l.1
  · rw [e,f]
    exact l.2.trans ((c.get_bit s).trans k.2.symm)
  rw [f,w]
  rw [c.next_bit,←c.get_bit] at o
  change Stored _ (!(build (compile stroke p) (result c.second x) 36))
  rw [l.2]
  exact o

theorem visits {x : Nat} {s : Slot} (h : s.pattern.has x)
    (cs ds : List Cmd) (c : Cmd) (p : Rail) :
    let z := source (program (cs++c::ds)) p x
    Record (frame z (duration cs) (travel cs)) c (compute cs s).bit := by
  obtain ⟨u,v⟩ := execute cs s h
  dsimp only [duration,travel]
  rw [(append _ _).1,through u,show program (c::ds)=c.code++program ds by simp [program],sources]
  exact record v c _

end Rule30.Watched.Control.Motion.Vault
