import Rule30.WatchHeadExit

/-!
The common terminal operation loads the bit, applies the three-cycle
and sends the resulting low register to the stationary accumulator.
-/
namespace Rule30.Watched.Control.Motion.Head

open FeedRail Store Vault Vault.Ray
open Twelve.Guard (deadline)

def lastCode := loader 6 ++ Duet.packet .cycle

theorem last_size : width lastCode=229 ∧ time lastCode=560 := by
  have a : width (Duet.packet .cycle)=132 ∧ time (Duet.packet .cycle)=380 := by
    have g := Duet.packets .cycle
    rw [Prod.mk.injEq] at g
    exact g
  rw [lastCode,(plus _ _).1,(plus _ _).2,loader_size.1,loader_size.2,a.1,a.2]
  decide

theorem last_ok (x : Nat) :
    legal lastCode x=true ∧ Twelve.Tag (result lastCode x) (x.testBit 0) := by
  obtain ⟨a,b⟩ := Ray.loaded x
  obtain ⟨e,u⟩ := Duet.correct b .cycle
  obtain ⟨_,_,_,f,g⟩ := join (loader 6) (Duet.packet .cycle) (fun _ => false) x
  rw [lastCode,f,g,a,e]
  have t := u.tag
  rw [show Duet.first (Duet.act .cycle (position (x.testBit 0)))=x.testBit 0 by
    cases x.testBit 0 <;> rfl] at t
  exact ⟨rfl,t⟩

def finalHead (n : Nat) (h : n≤229) :=
  Block.scan template n lastCode (by rw [last_size.1];exact h)
    (by rw [last_size.1,last_size.2];omega)

def finalMargin (n : Nat) := added n+(229+186*280)

theorem final_wall {n : Nat} (h : n≤229) (e : n%2=0) :
    (finalHead n h).Margin (finalMargin n) := by
  intro p a g f
  have t := Motion.fixed g lastCode (by rw [last_size.2])
  rw [last_size.1,last_size.2] at t
  have u : Tail (compile lastCode p) (229+186*280+a) (decide (n%2=1)) := by
    rw [e];exact t
  rw [finalMargin,Nat.add_assoc]
  exact Ray.wall _ (a:=229+186*280+a) u (by omega) _

theorem final_ok {n x : Nat} (h : n≤229) (a : ∀ i<n,readout x i=readout template i) :
    (finalHead n h).good x ∧
    Twelve.Tag ((finalHead n h).update x) ((walk x n).testBit 0) := by
  dsimp only [finalHead,Block.scan]
  obtain ⟨c,e⟩ := last_ok (walk x n)
  exact ⟨⟨a,c⟩,e⟩

structure Terminal {α : Type} (d : Drive α) where
  margin : α → Nat
  wall : ∀ f,(d.act f).Margin (margin f)
  final : Block
  size : Nat
  period : final.Margin size
  read : ∀ {x b},d.shape x b → final.good x ∧ Twelve.Tag (final.update x) b

namespace Terminal

variable {α : Type} {d : Drive α}

def block (t : Terminal d) (fs : List α) := (d.text fs).next t.final
def extension (t : Terminal d) (fs : List α) := (fs.map t.margin).sum+t.size

theorem bounded (t : Terminal d) (fs : List α) :
    (t.block fs).Margin (t.extension fs) := by
  apply Block.Margin.next
  · exact Block.Margin.chain (ms:=d.act) (ks:=t.margin) (fun i => t.wall i) fs
  exact t.period

theorem encoded (t : Terminal d) (fs : Code (List α)) (xs : Code Nat)
    (ops : Code (List Instruction)) (w : List Bool) :
    let m := fun v => t.block (fs v)
    let n := fun v => (m v).startAt
    let a := fun v => (m v).length (t.extension (fs v)) (ops v)
    let p := fun v => (m v).patch (ops v)
    (FeedRail.encoding n a p xs).row w=(m w).initial (xs w) (ops w) :=
  Block.encoded (fun v => t.block (fs v)) (fun v => t.extension (fs v))
    xs ops w (t.bounded (fs w))

theorem schedule (t : Terminal d) {x : Nat} {b : Bool} (h : d.shape x b)
    (fs : List α) (ops : List Instruction) :
    let m := t.block fs
    match verdict ops (Head.compute (fs.map d.meaning) b) with
    | none => ¬alarm.eventually (m.initial x ops)
    | some i => First (m.initial x ops) (deadline m.steps+(100*i+1)) := by
  obtain ⟨u,v⟩ := Drive.execute h fs
  obtain ⟨g,e⟩ := t.read v
  exact Block.schedule (m:=t.block fs) (x:=x) ⟨u,g⟩ e ops

end Terminal
end Rule30.Watched.Control.Motion.Head
