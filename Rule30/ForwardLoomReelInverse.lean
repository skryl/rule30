import Rule30.ForwardLoomReel
import Rule30.RoutingSync

/-! Every time phase of both tiles contains 010. Consequently a shift
into this family has a unique past, even allowing an arbitrary initial
row. A finite eastern cutoff costs at most 52 sites per earlier tick. -/
namespace Rule30.ForwardLoom.Reel
open HiddenTile Routing.Sync

private def anchor (t : Nat) := ((0x60300741067905a112c41:Nat) >>> (5*t))%32

private theorem clock010 : ∀ t : Fin 17,let u := anchor t.val
    u<24 ∧ ∀a,
    (clock a t.val).testBit u=false ∧
    (clock a t.val).testBit (u+1)=true ∧
    (clock a t.val).testBit (u+2)=false := by decide +kernel

theorem mark (f : Labels) (t : Nat) (i : Int) :
    ∃ p,i<p ∧ p+3≤i+52 ∧ Mark (slide (run (row f) t) 1) p := by
  let j := (i+25-↑t)/26+1
  let u := anchor ((1+(t+1))%17)
  have r := clock010 ⟨(1+(t+1))%17,by omega⟩
  have l : u<24 := r.1
  let p := 26*j+↑u-25+↑t
  refine ⟨p,by unfold p j;omega,by unfold p j;omega,?_⟩
  have g (a : Nat) (e : a≤2) :
      slide (run (row f) t) 1 (p+↑a)=
        (clock (f j) ((1+(t+1))%17)).testBit (u+a) := by
    rw [slide,←run_add,shifted,now,braid,lane,clock_mod,
      show (p+↑a+↑(1:Nat)+25-↑(t+1:Nat))/26=j by unfold p;omega,
      show ((p+↑a+↑(1:Nat)+25-↑(t+1:Nat))%26).toNat=u+a by unfold p;omega]
  have r := g 0 (by decide)
  simp only [Int.natCast_zero,Int.add_zero,Nat.add_zero] at r
  have q := (clock010 ⟨(1+(t+1))%17,by omega⟩).2 (f j)
  exact ⟨r.trans q.1,(g 1 (by decide)).trans q.2.1,(g 2 (by decide)).trans q.2.2⟩

variable {x : Row} {f : Labels} {t : Nat} {b : Int}

theorem rewind (h : ∀ i≤b,run x t i=run (row f) t i) :
    ∀i≤b-52*↑t,x i=row f i := by
  induction t generalizing b with
  | zero => simpa [run] using h
  | succ t ih =>
    rw [show b-52*↑(t+1:Nat)=b-52-52*↑t by omega]
    apply ih
    intro i l
    obtain ⟨p,u,v,w⟩ := mark f t i
    have same : Strip (slide (run (row f) t) 1) (slide (run x t) 1)
        (slide (run (row f) t) 1) i (p+3) := by
      have k (j : Int) (e : j<p+3) :
          slide (run x t) 1 j=slide (run (row f) t) 1 j := by
        rw [slide,slide,←run_add,←run_add]
        exact h _ (by omega)
      exact ⟨k,fun j _ => k j⟩
    exact (undo same w (by omega)).same i u

theorem unique (h : run x t=run (row f) t) : x=row f := by
  funext i
  exact rewind (b:=i+52*↑t) (fun j _ => congrFun h j) i (by omega)

end Rule30.ForwardLoom.Reel
