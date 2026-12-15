import Rule30.CyclicScanColumn

/-! The seven consecutive bits 0001000 at site −13 alone decide
the same predicate as the spatial detector. No time or phase test is
included. The terminal stripe excludes future matches on all negative
controls. -/
namespace Rule30.CyclicScan
open HiddenTile HiddenTile.Pace HiddenTile.Pace.Piece
open Ruler (frame)
set_option Elab.async false

namespace Column

private theorem phaseRewind (t s u : Nat) (e : t%17=s%17) :
    Station.rewind t u=Station.rewind s u := by
  induction u generalizing t s with
  | zero => rfl
  | succ u ih =>
    have v := ih (t+1) (s+1) (by omega)
    have k (y : Nat → Bool) (n : Nat) : Station.ladder t y n=Station.ladder s y n := by
      induction n with
      | zero => simp only [Station.ladder,lane,clock,e]
      | succ n z => rw [Station.ladder,Station.ladder,z]
    rw [Station.rewind,Station.rewind,v]
    funext i;rw [k]

/-- Last 18 ticks, indexed backwards from the deadline. Zero
denotes every time on or after the striped control has arrived. -/
def ending (u : Nat) :=
  if u=0 then true else
  if u<13 then Station.rewind ((34-u)%17) u (12-u)
  else lane false ((34-u)%17) ((u:Int)-15)

private theorem rejection :
    ∀ u : Fin 19, ¬ ∀ k : Fin 7, ending (u.val-k.val)=decide (k.val=3) := by
  decide +kernel

variable {w : Input} {t : Nat}

theorem endSite (h : 0<high w) (l : deadline w.length≤t+18) :
    run (board w) t (-13)=ending (deadline w.length-t) := by
  let d := deadline w.length
  let u := d-t
  by_cases f : d≤t
  · have g := stripe h (t-deadline w.length) (-13) (by decide)
    rw [Nat.add_sub_of_le f] at g
    rw [g,ending,if_pos (Nat.sub_eq_zero_of_le f)];rfl
  have b : t<deadline w.length := Nat.lt_of_not_ge f
  have m : t%17=(34-u)%17 := by unfold u d deadline at *;omega
  change _=ending u
  rw [ending,if_neg (by unfold u;omega)]
  by_cases y : u<13
  · have a := trace h t u (by unfold u d;omega) (12-u)
    rw [frame,port,show -↑(deadline w.length)-↑(12-u:Nat)-1+↑t= -13 by unfold u d at *;omega,
      phaseRewind t ((34-u)%17) u (by omega)] at a
    rw [if_pos y,a]
  have a := guardBits h b (u-13) (by unfold u d;omega)
  rw [frame,port,show -↑(deadline w.length)+↑(u-13:Nat)+↑t= -13 by unfold u d at *;omega,
    show ↑(u-13:Nat)-2=(u:Int)-15 by omega] at a
  rw [if_neg y,a]
  simp only [lane,clock,Nat.mod_mod,m]

theorem silent (h : 0<high w) (t : Nat) : ¬seen (board w) t := by
  intro q
  by_cases l : deadline w.length≤t+18
  · apply rejection ⟨deadline w.length-t,by omega⟩
    intro k
    rw [show deadline w.length-t-k.val=deadline w.length-(t+k.val) by omega,
      ←endSite h (by omega)]
    exact q k
  obtain ⟨j,p,r,c,e,f,_⟩ := stage h (show t<deadline w.length by omega)
  apply exclude c (-19-↑t) (by
    rw [width_append,show width Balance.tail=234 by decide]
    unfold port at e;omega) (by omega)
  intro k
  have a := k.isLt
  rw [←Ruler.add,←upper _ _ _ (by unfold port;omega),frame,
    show -19-↑t+6-↑k.val+↑(t+k.val)=(-13:Int) by omega]
  exact q k

private theorem arrivalBits (k : Fin 7) :
    (table middle (42+k.val)).low.testBit (77-(42+k.val))=decide (k.val=3) := by
  decide +revert +kernel

theorem pulse (h : high w=0) : seen (board w) (report w.length+42) := by
  have x : Installed (raw w) (launch w.length) (runway w++Balance.tail) := installed w
  have v := x.travel
  have g := shape w
  rw [show 68+ticks (runway w)=report w.length by unfold report;omega,
    show launch w.length-↑(width (runway w))= -12-↑(report w.length) by
      unfold launch report;omega] at v
  intro k
  have z := k.isLt
  have p := Balance.common (show 42+k.val<68 by omega)
    (v.strip (42+k.val) (by change _≤68;omega)).2
  have b := p (77-(42+k.val)) (by omega)
  rw [←Ruler.add,←upper _ _ _ (by
    change port w.length≤ -12-↑(report w.length)-78+_
    unfold port deadline report;omega),frame,
    show -12-↑(report w.length)-↑(span middle)+↑(77-(42+k.val))+
      ↑(report w.length+(42+k.val))=(-13:Int) by
        rw [show span middle=78 by rfl];omega,arrivalBits k] at b
  rw [Nat.add_assoc]
  exact b

theorem correct (v : List Bool) :
    Halts CTS.next CTS.halted (CTS.initial CyclicBank.program v) ↔ ∃ t, seen (Rule30.CyclicScan.code.row v) t := by
  rw [encoded]
  constructor
  · intro h;exact ⟨_,pulse ((stops v).mp h)⟩
  rintro ⟨t,b⟩
  exact (stops v).mpr (Nat.eq_zero_of_not_pos fun h => silent h t b)

end Column

end Rule30.CyclicScan
