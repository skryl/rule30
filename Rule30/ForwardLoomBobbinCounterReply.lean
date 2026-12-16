import Rule30.ForwardLoomBobbinCounterShift

/-! The carry travels from the low command to the next high command.
The next low lies before the current high's packet. Therefore only
the low operand shifts that sample. Both packets shift the high one. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Gear.Counter
set_option Elab.async false
open HiddenTile.Ivy.Fifo (Word line)
open Ring (Pair Bank tally)

def replace (w : Word) (i : Index) (l : Bank) (d : Pair) :=
  (w.set (work l+high i) d.1).set (work l+low i) d.2

theorem bound (v : Bool) : v.toNat≤1 := by cases v <;> decide

theorem response (i : Index) (l r : Bank) (c d : Pair) :
    let w := page i (l++c::r)
    let y := output (phi i) (replace w i l d)
    y[work l+low (i+1)]?=some (inc d).2 ∧
    y[work l+high (i+1)]?=some (inc d).1 := by
  let w := page i (l++c::r)
  let a := work l+high i
  let b := work l+low i
  have step : output (phi i) w=page (i+1) (l++c::r) :=
    ((bodyStep i false (l++c::r)).join (endStep i)).next
  obtain ⟨p,q,e,f,g,m,n⟩ := checked i c
  obtain ⟨_,lt,_,lp,hp⟩ := dates i
  obtain ⟨lo,_,_,_,_⟩ := dates (i+1)
  have neutral (k : Nat) : phase (work l+k)=phase k := by
    apply Fin.ext
    change (12765*l.length+k)%5=k%5
    omega
  have ac : phi i+phase a=2 := by unfold a;rw [neutral,hp]
  have bc : phi i+phase b=2 := by unfold b;rw [neutral,lp]
  have ba : b<a := by unfold b a; omega
  obtain ⟨h1,t1⟩ := point p l r
  obtain ⟨h2,t2⟩ := point q l r
  have eh : (w.set a d.1)[b]?=some (data i c).2 := by
    rw [List.getElem?_set_ne (by omega)]
    exact h1
  have et : tally (phi i) ((w.set a d.1).take b)=work l+amount i c false (low i) := by
    rw [List.take_set_of_le (by omega)]
    exact t1
  have dv := bound d.2
  have du := bound d.1
  have ov := bound (data i c).2
  have ou := bound (data i c).1
  dsimp only [replace]
  constructor
  · have z := before h2 ac d.1 (d:=work l+lowPos i c d.2)
      (by rw [t2];unfold lowPos;omega)
    rw [after eh bc d.2 (e:=work l+lowPos i c d.2)
        (by rw [et];omega) (by unfold lowPos;omega),z,step]
    exact (point (m d.2) l r).1
  let k := work l+high (i+1)+5*(data i c).2.toNat-5*d.2.toNat
  have z := after h2 ac d.1 (d:=k) (e:=work l+highPos i c d.1 d.2)
    (by rw [t2];unfold k;omega) (by unfold k highPos;omega)
  rw [after eh bc d.2 (e:=k) (by rw [et];omega) (by unfold k;omega),z,step]
  exact (point (n d.1 d.2) l r).1

end Rule30.ForwardLoom.Bobbin.Fifo.Gear.Counter
