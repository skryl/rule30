import Rule30.Quad.AmpStage

/-!
The outgoing carrier leaves the entire lower half-line independent
of the incoming command and of both possible changes to the write.
Only two rays need a finite check. The others follow by locality.
-/
namespace Rule30.Quad.Amp
open Ruler Packet Plan.Packed Glider
open Glider.Courier (Below)

variable {x y z : Row} {j : Int} {u v : Bool} {g : Op}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem check (d e b : Bool) (l k : Fin 4) (u v : Bool) :
    let g : Op := ⟨d,e,b⟩
    let a := join 1 2 l.val g.pack
    agree 2 (evolve (evolve (join 1 (2+14) a k.val) 2 ^^^ mask 16 u v) 6)
      (evolve a 8)=true := by
  decide +revert +kernel

private theorem fringe (h : At x j g) {l : Fin 4} (low : Has x (j-16) 2 l.val)
    (e : Changes (frame x 2) y j u v (j-16)) :
    Has (frame y 6) (j-16) 2 (evolve (join 1 2 l.val g.pack) 8) := by
  have a : Has x (j-16+↑(2:Nat)) 14 g.pack := by
    rw [show j-16+↑(2:Nat)=j-14 by omega];exact h
  have p := Glider.after ((low.append a).append (pairHas _ _)) 2 (m:=14) (by decide)
  have b := e.has (w:=16) p (by omega) (by decide) (by decide)
  have c := Glider.after b 6 (m:=2) (by decide)
  have th :=
    (check g.d g.e g.z l (pair x (j-16+↑(2+14:Nat))) u v)
  exact c.replace (Nat.le_refl _) th

theorem At.separate (h : At x j g) (low : Below x z j)
    (edit : ∀ lo,Changes (frame x 2) y j u v lo) :
    Below (frame y 6) (frame z 8) (j-14) := by
  intro k hk
  by_cases far : k<j-16
  · rw [show (8:Nat)=2+6 by decide,add,frame,frame]
    apply light_cone
    intro i a b
    rw [edit i i (by omega) (by omega),if_neg (by omega),if_neg (by omega),Bool.xor_false,
      frame,frame]
    exact light_cone (fun l _ r => low l (by omega))
  have p := pairHas x (j-16)
  have p' : Has z (j-16) 2 (pair x (j-16)).val :=
    fun i hi => (p i hi).trans (low _ (by omega))
  have a := fringe h p (edit _)
  have b := fringe (x:=z) (g:=g) (j:=j) (fun i hi => (h i hi).trans (low _ (by omega))) p'
    (unchanged _ _ _)
  rw [←add] at b
  have eq := (a (k-(j-16)).toNat (by omega)).symm.trans (b _ (by omega))
  rwa [show j-16+↑(k-(j-16)).toNat=k by omega] at eq

theorem At.pass (h : At x j g) (low : Below x z j) :
    Below (frame x 8) (frame z 8) (j-14) := by
  have a := h.separate low (unchanged _ _)
  rwa [←add] at a

end Rule30.Quad.Amp
