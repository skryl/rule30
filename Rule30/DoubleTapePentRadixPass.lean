import Rule30.DoubleTapePentRadix

/-!
The phase is ready for the next pass as soon as it returns.
The entire lower continuation survives a single output-bit edit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Pass
open Two.Feedback Routing.Op
open Prime (Reg digit)
open Five.Guarded (after_after)
set_option Elab.async false

def gap (p : Pass) := Prime.gap p.k
def margin (p : Pass) := 470+p.gap
def period (p : Pass) := 6640+11*p.gap
def date (p : Pass) := 547+p.gap
def cut (p : Pass) := 801+2*p.gap
def site (p : Pass) : Int := -255-(p.gap:Int)
def source (p : Pass) : Int := -256-2*(p.gap:Int)
def make (p : Pass) (y : Row) := unpack (p.device (Pent.supply p.margin y))
def edit (p : Pass) (x : Row) := Recurrent.toggle (run x p.date) p.site
def incoming (p : Pass) (x : Row) := !(run x 546 p.source)
def written (p : Pass) (x : Row) := run x p.date p.site

def Installed (p : Pass) (x y : Row) (q : Reg) :=
  Down x (p.make y) ∧ Mode x (mode q)

variable {p : Pass} {x y : Row} {q : Reg} {n : Nat}

theorem timing (p : Pass) : p.period=6684+44*p.k := by
  change 6640+11*(4+4*p.k)=_
  omega

theorem lengths (p : Pass) :
    p.date+(130+(455+Quad.time p.margin))=p.period ∧
    p.cut+(190+(611+Quad.cells p.margin))=p.period := by
  unfold date cut Quad.time Quad.cells margin period
  omega

theorem preserve (p : Pass) (a : Pins x n y) :
    Pins (p.make x) (p.period+n) (p.make y) := by
  have e := (reader p.div).preserve p.k (!p.bit) (Pent.supply.pins p.margin a)
  rw [count] at e
  have h := unpack.pins e
  rw [show 779+(20+2*Front.distance p.k 0+19*10+(613+Quad.cells p.margin+n))=p.period+n by
    have := p.lengths.2;unfold cut gap Prime.gap at this;omega] at h
  exact h

theorem Installed.release (a : p.Installed x y q) :
    Five.Held (port x 41) (p.device (Pent.supply p.margin y)) (packet q) :=
  Pent.release (y:=p.device (Pent.supply p.margin y)) a.1 a.2

theorem aligned (p : Pass) (x : Row) :
    p.pin (port x 41)=Five.Guarded.after x p.date p.cut := by
  rw [pin,Front.Cell.written_eq,at533,after_after]
  change Five.Guarded.after x (533+(14+p.gap)) (781+(20+2*p.gap))=_
  rw [show 533+(14+p.gap)=p.date by unfold date;omega,
    show 781+(20+2*p.gap)=p.cut by unfold cut;omega]

theorem Installed.input (a : p.Installed x y q) : p.incoming x=p.bit := by
  have v := (Front.Receiver.spacing a.release).1
  change Recurrent.frame (port x 41) 1 (-2-2*(p.gap:Int))=(!p.bit) at v
  rw [Three.Cards.recurrent_after,at533,after_after,Five.Guarded.after,shift,Ruler.frame,
    show 533+13*1=546 by rfl,
    show -2-2*(p.gap:Int)+ -↑(781+19*1:Nat)+↑(546:Nat)=p.source by unfold source;omega] at v
  rw [incoming,v,Bool.not_not]

theorem Installed.output (a : p.Installed x y q) : p.written x=digit p.bit q := by
  have v := write a.release
  rw [aligned,Five.Guarded.after,shift,Ruler.frame,
    show -1+ -(p.cut:Int)+p.date=p.site by unfold site date cut;omega] at v
  exact v

theorem Installed.adder (a : p.Installed x y q) :
    p.written x=(p.incoming x ^^ saved x ^^ carry x) ∧ p.written x=(p.incoming x ^^ flag x) := by
  have h := local_read a.2
  rw [a.output,a.input,h.2,show saved x=q.1 from congrArg Prod.fst h.1,
    show carry x=q.2 from congrArg Prod.snd h.1,digit,Bool.xor_assoc]
  exact ⟨rfl,rfl⟩

theorem Installed.send (a : p.Installed x y q) :
    Down (run x p.period) y ∧ Mode (run x p.period) (mode (p.dest q)) := by
  have e := Pent.send (q:=mode (p.dest q)) (d:=p.margin) (y:=y) (answer a.release)
  dsimp only at e
  rw [aligned,Three.Cards.recurrent_after,after_after,after_after,
    show 13*10=130 by rfl,show 19*10=190 by rfl,p.lengths.1,p.lengths.2,
    ←Three.Cards.run_after] at e
  exact e

theorem single (p : Pass) (x : Row) (j : Int) :
    p.edit x j≠run x p.date j ↔ j=p.site := Recurrent.toggle_one _ _ _

theorem edit_eq (p : Pass) (x : Row) :
    Recurrent.toggle (p.pin (port x 41)) (-1)=
      Five.Guarded.after (p.edit x) 0 (p.cut-p.date) := by
  funext j
  rw [aligned,edit]
  simp only [Five.Guarded.after,shift,Ruler.frame,run,Int.ofNat_zero,Int.add_zero,
    Recurrent.toggle,site,cut,date]
  split
  · rw [if_pos (by omega)];congr 2;omega
  rw [if_neg (by omega)];congr 1;omega

theorem Installed.returned (a : p.Installed x y q) :
    let z := run (p.edit x) (p.period-p.date)
    Down z y ∧ Mode z (mode (p.flip.dest q)) := by
  have e := Pent.send (q:=mode (p.flip.dest q)) (d:=p.margin) (y:=y) (switched a.release)
  dsimp only at e
  have t : 0+(130+(455+Quad.time p.margin))=p.period-p.date := by have := p.lengths.1;omega
  have w : p.cut-p.date+(190+(611+Quad.cells p.margin))=p.period-p.date := by
    obtain ⟨r,s⟩ := p.lengths;unfold date cut at *;omega
  rw [edit_eq,Three.Cards.recurrent_after,after_after,after_after,
    show 13*10=130 by rfl,show 19*10=190 by rfl,t,w,←Three.Cards.run_after] at e
  exact e

theorem Installed.feedback (a : p.Installed x y q) (d : p.div=true) :
    saved (run x p.period)=p.written x ∧
    saved (run (p.edit x) (p.period-p.date))=(!p.written x) := by
  have b := congrArg Prod.fst (local_read a.send.2).1
  have c := congrArg Prod.fst (local_read a.returned.2).1
  change saved _=(p.dest q).1 at b
  change saved _=(p.flip.dest q).1 at c
  rw [b,c,a.output,dest,dest,flip]
  simp only [d]
  exact ⟨rfl,(Prime.step true p.bit q).2.1⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Radix.Pass
