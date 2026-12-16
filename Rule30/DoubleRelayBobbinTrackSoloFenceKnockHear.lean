import Rule30.DoubleRelayBobbinTrackSoloFenceKnockSet

/-! Any visit produces exactly one announcement. A long run of zeros cannot
start another one, even when the bit after the announcement is low. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Knock
open Rotor.Front.Pair.Compass
open ForwardLoom.Spur (heads)
open Post
set_option Elab.async false
set_option maxHeartbeats 2000000

open Pair (arrival steps fire tune)
variable {s : Job} {p : Stage s} {x : Row}

theorem Ready.opened (h : Ready p x) :
    Wire.Open (run x (fire p)) (11+↑(steps p)) (steps p) := by
  intro j l
  let r := p.depth+2*j+1
  have a := Pair.release p
  have v : p.depth<r ∧ r<arrival p ∧ r%2≠p.depth%2 := by unfold r;omega
  have g := h.atDepth v.1 (by omega)
  rw [Wire.choose,if_pos (by omega),if_neg v.2.2,target,decide_eq_false (by omega),
    Ruler.frame,show (r-p.depth-1)/2=j by unfold r;omega,
    (Pair.room p).2,run_add] at g
  have := Pair.room p
  rwa [show (11:Int)-↑r+↑(fire p+j:Nat)=11+↑(steps p)-↑j-1 by unfold r;omega] at g

theorem Ready.polarity (h : Ready p x) :
    run (Wire.set (run x (fire p)) (11+↑(steps p)) true) (steps p) 11=false := by
  have a := Pair.release p
  have b := Pair.spacious p
  have u := h.atDepth (d:=arrival p) (by omega) (by omega)
  have v : Wire.set (Ruler.frame x (fire p)) (11-↑p.depth) true=
      HiddenTile.Fir.view (Wire.set (run x (fire p)) (11+↑(steps p)) true) (↑(fire p)) := by
    funext i
    rw [Wire.set,Ruler.frame,HiddenTile.Fir.view,Wire.set,Int.add_comm i]
    split <;> split <;> first | rfl | omega
  rw [Wire.choose,if_neg (by omega),target,decide_eq_false (by omega),b.2,
    v,Ruler.frame,HiddenTile.Fir.view_run,HiddenTile.Fir.view,
    show ↑(fire p)+((11:Int)-↑(arrival p)+↑(arrival p-fire p:Nat))=11 by omega,
    show arrival p-fire p=steps p by omega] at u
  exact u

theorem Ready.toggle (h : Ready p x) (b : Bool) :
    run (Wire.set (run x (fire p)) (11+↑(steps p)) b) (steps p) 11=(!b) := by
  have u := Wire.across_set h.opened true (steps p) (Nat.le_refl _)
  have v := Wire.across_set h.opened b (steps p) (Nat.le_refl _)
  rw [Int.add_sub_cancel,h.polarity,Bool.xor_false,Bool.xor_true] at u
  rw [Int.add_sub_cancel,u] at v
  exact (show ∀a b c : Bool,(!a ^^ c)=(a ^^ b) → c=(!b) by decide) _ _ _ v

theorem Ready.launched (h : Ready p x) :
    run x (fire p) (11+↑(steps p))=heads s.source s.payload p.rank := by
  rw [←Pair.head p]
  have := Pair.room p
  have := p.margin
  exact light_cone (fun _ l _ => (h.priority _ (by omega)).symm)

theorem Ready.output (h : Ready p x) :
    run x (arrival p) 11=(!heads s.source s.payload p.rank) := by
  have g := h.toggle (run x (fire p) (11+↑(steps p)))
  rwa [Wire.same,←run_add,h.launched] at g

theorem Ready.last (h : Ready p x) {t : Nat} (a : t+5=arrival p) :
    run x (t+1) 11=true ∧ (run x (t+2) 11=true ∨ run x t 11=false) ∧
    run x (t+3) 11=false ∧ run x (t+4) 11=false := by
  have := Pair.spacious p
  have := Pair.release p
  exact (suffix h.opened a (h.high (by omega) (by omega) (by omega))).mpr (h.low (by omega))

theorem Ready.classify (h : Ready p x) {t : Nat} (a : p.beginAt≤t+3)
    (l : t+3≤arrival p) (g : run x (arrival p+1) 11=true) :
    bell x t ↔ t+5=arrival p := by
  refine ⟨?_,fun e => h.last e⟩
  intro z
  have u := (h.last (t:=arrival p-5) (by have := Pair.progress p;omega))
  rcases (show t+6<arrival p ∨ t+6=arrival p ∨ t+5=arrival p ∨
      t+4=arrival p ∨ t+3=arrival p by omega) with v|v|v|v|v
  · exact False.elim (h.quiet a v z.2.2)
  · rw [show arrival p-5=t+1 by omega] at u
    rcases u.2.1 with e|e
    · exact False.elim (Bool.noConfusion (z.2.2.1.symm.trans e))
    exact False.elim (Bool.noConfusion (z.1.symm.trans e))
  · exact v
  · have f : run x (t+2) 11=false := h.low (by omega)
    have w : run x t 11=true := by
      rw [show t=arrival p-5+1 by have := Pair.progress p;omega]
      exact u.1
    rcases z.2.1 with e|e
    · exact False.elim (Bool.noConfusion (f.symm.trans e))
    exact False.elim (Bool.noConfusion (w.symm.trans e))
  · rw [←v] at g
    exact False.elim (Bool.noConfusion (z.2.2.2.symm.trans g))

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Knock
