import Rule30.DoubleRelayBobbinTrackQuietAnchorNorProgram

/-! The physical triple at each step is 1,c,q.
Edits of c and q are independent and preserve the entire
compiled continuation on the west. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Nor
open Watched.Control
open Watched.Control.Motion
open Watched.Control.Motion.Vault
open Watched.Control.Motion.Vault.Ray (walk wire Report)
open Watched.Control.FeedRail renaming shift → railShift
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
open Fork (hit toggle)

def cell (b : Nat) (u : Word) : Int := ↑(Motion.width (program u)+Motion.distance b)+1

theorem address (b : Nat) (u v : Word) :
    cell b (u++v)-↑u.length=cell b v := by
  rw [cell,cell,(size _).1,(size _).1,List.length_append];omega

theorem bit (b : Nat) (u : Word) (x : Nat) : chain b u x (cell b u)=x.testBit 0 := by
  rw [flat,cell,railShift,show ∀v : Nat, (↑v:Int)+1-↑v=1 by intros;omega]
  rfl

theorem rule (c : Bool) (v : Word) (p : Rail) :
    compile (program (c::v)) p=FeedRail.insert 1 c.toNat (Watched.Control.shove (compile (program v) p) true) := by
  rw [program,stages,List.flatMap_cons,←stages,List.append_assoc]
  rfl

theorem pins (b x : Nat) (c : Bool) (v : Word) :
    let j := cell b (c::v)
    let y := chain b (c::v) x
    y (j-2)=true ∧ y (j-1)=c ∧ y j=x.testBit 0 := by
  dsimp only
  refine ⟨?_,?_,bit _ _ _⟩
  · rw [flat,cell,railShift,show ∀k : Nat,(↑k:Int)+1-2-↑k= -↑(1:Nat) by intros;omega,
      Watched.Control.left,rule,FeedRail.insert,if_neg (by decide)]
    rfl
  rw [flat,cell,railShift,show ∀k : Nat,(↑k:Int)+1-1-↑k=0 by intros;omega,
      Watched.Control.center,rule,FeedRail.insert,if_pos (by decide)]
  cases c <;> decide

theorem tag (b x : Nat) (c : Bool) (v : Word) :
    run (chain b (c::v) x) 1 (cell b (c::v)-1)=gate c (x.testBit 0) := by
  obtain ⟨u,l,r⟩ := pins b x c v
  rw [run,run,Rule30.step,show ∀i : Int,i-1-1=i-2 by intros;omega,
    u,l,Int.sub_add_cancel,r]
  simp [localRule,gate]

theorem operand (b x : Nat) (c : Bool) (v : Word) (r : Bool) :
    hit (chain b (c::v) x) (cell b (c::v)-1) r=chain b ((c ^^ r)::v) x := by
  funext i
  by_cases g : i=cell b (c::v)-1
  · have e : cell b (c::v)=cell b ((c ^^ r)::v) := by
      rw [cell,cell,(size _).1,(size _).1,List.length_cons,List.length_cons]
    rw [g,Fork.at_site,(pins _ _ _ _).2.1,e,(pins _ _ _ _).2.1]
  rw [hit,if_neg g,flat,flat,railShift,railShift,rule,rule,(size _).1,(size _).1,
    List.length_cons,List.length_cons,build,build]
  rw [cell,(size _).1,List.length_cons] at g
  split
  · rw [FeedRail.insert,FeedRail.insert,if_neg (by omega),if_neg (by omega)]
  rfl

theorem carried (b x : Nat) (u : Word) (s : Bool) :
    hit (chain b u x) (cell b u) s=chain b u (toggle x 0 s) := by
  rw [flat,flat,cell]
  exact Wave.insert _ _ 0 _ _

def revise (b x : Nat) (c : Bool) (v : Word) (r s : Bool) :=
  hit (hit (chain b (c::v) x) (cell b (c::v)) s) (cell b (c::v)-1) r

theorem replacement (b x : Nat) (c : Bool) (v : Word) (r s : Bool) :
    revise b x c v r s=chain b ((c ^^ r)::v) (toggle x 0 s) := by
  rw [revise,carried,operand]

theorem decision (b x : Nat) (c : Bool) (v : Word) (r s : Bool)
    (fit : v.length+1+560≤b) :
    Report (revise b x c v r s) (Fork.waitFor b (v.length+1))
      (eval v (gate (c ^^ r) (x.testBit 0 ^^ s))) := by
  rw [replacement]
  have e := signal (b:=b) (t:=0) (u:=((c ^^ r)::v)) (x:=toggle x 0 s)
    (z:=chain b ((c ^^ r)::v) (toggle x 0 s)) rfl (by rw [List.length_cons,Nat.zero_add];exact fit)
  rw [Fork.toggle_bit,if_pos rfl,Nat.zero_add] at e
  exact e

end Rule30.DoubleRelay.Bobbin.Track.Quiet.Anchor.Nor
