import Rule30.TappedMux

namespace Rule30.Ruler.Tapped.Six.Route
open CoupledCPU CoupledCPU.Interleave

/-- A true selector writes D. A false one writes Z. -/
def target (j : Bool) : Int := if j then -18 else -19
def put (x : Row) (d z : Bool) : Row := fun j =>
  if j=target true then d else if j=target false then z else x j
def replaced (b d z : Bool) :=
  (if b then 0xfbf2ddd441 else 0xfbf2ddd001)+4*d.toNat+2*z.toNat

variable {x : Row} {b : Bool}

theorem Ready.written (h : Ready x b) :
    Strip (frame x 24576) (data (slot b 1)) := h.steps 1

theorem Ready.write (h : Ready x b) (j : Bool) :
    frame x 24576 (target j)=(x (target j) ^^ decide (j=x (-10))) := by
  have p := h.written
  rw [h.source]
  cases j
  · change frame x 24576 (-20+↑(1:Nat))=(x (-20+↑(1:Nat)) ^^ _)
    rw [← p.body 1 (by decide),← Strip.body h 1 (by decide)]
    cases b <;> decide
  change frame x 24576 (-20+↑(2:Nat))=(x (-20+↑(2:Nat)) ^^ _)
  rw [← p.body 2 (by decide),← Strip.body h 2 (by decide)]
  cases b <;> decide

private theorem patched {y : Row} (h : Strip y (data (slot b 1))) (d z : Bool) :
    Strip (put y d z) (replaced b d z) := by
  have table : ∀ (b d z : Bool) (i : Fin 40),
      (replaced b d z).testBit i.val =
        if i.val=2 then d else if i.val=1 then z else (data (slot b 1)).testBit i.val := by
    decide +kernel
  constructor
  · intro i hi
    have q := table b d z ⟨i,hi⟩
    dsimp only at q
    simp only [q,h.body i hi,put,show (-20+(i:Int)=target true) ↔ i=2 by unfold target;simp;omega,
        show (-20+(i:Int)=target false) ↔ i=1 by unfold target;simp;omega]
  intro j hj
  simp [put,target,show j≠ -18 by omega,show j≠ -19 by omega,h.tail _ hj]

private theorem view {a : Nat} (h : Strip x a) (t i : Nat) (lt : i+1+2*t≤40) :
    frame x t (-20+i)=(Packet.evolve a t).testBit i := by
  rw [(h.body.after (m:=i+1) t lt) i (by omega),frame]
  congr 1;omega

private theorem readings {y : Row} (h : Strip y (data (slot b 1))) (d z : Bool) :
    frame (put y d z) 10 (-20) = !(if b then d else z) ∧
    frame (put y d z) 26 (-20) = !(if b then d else z) := by
  have table : ∀ b d z : Bool,
      (Packet.evolve (replaced b d z) 10).testBit 0 = !(if b then d else z) ∧
      (Packet.evolve (scan (replaced b d z) 2) 2).testBit 0 = !(if b then d else z) := by
    decide +kernel
  have a := view (patched h d z) 10 0 (by decide)
  have c := view ((patched h d z).after 2) 2 0 (by decide)
  rw [← add] at c
  exact ⟨a.trans (table b d z).1,c.trans (table b d z).2⟩

theorem Ready.read (h : Ready x b) (d z : Bool) :
    let y := put (frame x 24576) d z
    frame y 10 (-20) = !(if x (-10) then d else z) ∧
    frame y 26 (-20) = !(if x (-10) then d else z) := by
  rw [h.source]
  exact readings h.written d z

theorem Ready.probe (h : Ready x b) :
    let y := frame x 24576
    frame y 26 (-20) = !(y (target (x (-10)))) ∧
    frame y 26 (-20) = x (-10) ∧ frame y 26 (-19)=false := by
  have r := view (h.written.after 2) 2 0 (by decide)
  have g := view (h.written.after 2) 2 1 (by decide)
  rw [← add] at r g
  have z : frame (frame x 24576) 26 (-20)=b := by
    apply r.trans
    cases b <;> decide +kernel
  dsimp only
  rw [z,h.source,h.write,h.source]
  refine ⟨?_,rfl,g.trans ?_⟩
  · cases b
    · have a := Strip.body h 1 (by decide)
      change false= !(x (-20+↑(1:Nat)) ^^ _)
      rw [← a];decide
    have a := Strip.body h 2 (by decide)
    change true= !(x (-20+↑(2:Nat)) ^^ _)
    rw [← a];decide
  cases b <;> decide +kernel

theorem Ready.one_site (h : Ready x b) (j : Bool) :
    let y := frame x 24576
    let v := Channel.flipAt y (target j)
    frame v 26 (-20) = (frame y 26 (-20) ^^ decide (j=x (-10))) := by
  let y := frame x 24576
  let v := Channel.flipAt y (target j)
  have eq : v=put y (v (target true)) (v (target false)) := by
    funext i
    unfold put
    split
    · rename_i e;rw [e]
    split
    · rename_i e;rw [e]
    unfold v
    rw [Channel.flipAt,if_neg]
    cases j <;> assumption
  change frame v 26 (-20) = _
  rw [eq,(h.read _ _).2,h.probe.1,h.source]
  change (!(if b then v (target true) else v (target false))) =
    ((!y (target b)) ^^ decide (j=b))
  cases j <;> cases b <;> simp [v,Channel.flipAt,target]

theorem next_cell {y : Row} (mask : y (-19)=false) :
    frame y 1 (-21) = (y (-21) ^^ y (-20)) ∧
    frame (Channel.flipAt y (-20)) 1 (-21) = (y (-21) ^^ !y (-20)) := by
  change (y (-21) ^^ (y (-20) || y (-19))) = _ ∧
    (Channel.flipAt y (-20) (-21) ^^
      (Channel.flipAt y (-20) (-20) || Channel.flipAt y (-20) (-19))) = _
  simp [mask,Channel.flipAt]

/-- At each of the two recurring borrow instructions, the new bit
selects one physical destination. A subsequent read selects that same
destination. The result controls the next physical update. -/
theorem route (k : Nat) (b : Bool) :
    let a := pre k b
    let x := frame a 1536
    let y := frame x 24576
    let w := frame y 26
    lower a=pair 0 (if b then 0 else 2) ∧
    lower x=Interleave.next lowOp (lower a) ∧
    x (-10)= !a (-10) ∧ x (-10)=b ∧
    upper x=pair 3 0 ∧
    (∀ j, y (target j)=(x (target j) ^^ decide (j=x (-10)))) ∧
    w (-20)= !y (target (x (-10))) ∧ w (-20)=b ∧
    frame w 1 (-21)=(w (-21) ^^ w (-20)) ∧
    frame (Channel.flipAt w (-20)) 1 (-21)=(w (-21) ^^ !w (-20)) := by
  obtain ⟨u,v,_,p,q,h⟩ := generated k b
  exact ⟨u,v,p,q,h.initial.1,h.write,h.probe.1,h.probe.2.1.trans q,next_cell h.probe.2.2⟩


theorem Ready.agree {y : Row} (hx : Ready x b) (hy : Ready y b) :
    ∀ j ≥ -20, x j=y j := by
  intro j lo
  by_cases hi : 20≤j
  · exact (Strip.tail hx j hi).trans (Strip.tail hy j hi).symm
  let i := (j+20).toNat
  have lt : i<40 := by unfold i;omega
  have eq : -20+(i:Int)=j := by unfold i;omega
  rw [← eq,← Strip.body hx _ lt,← Strip.body hy _ lt]

/-- These are two points on the ordinary orbit, half an upper round
apart. The whole active strip and right tail differ at just the
command bit. Both receive the same upper pair and then operate under
different instruction tables, forever. -/
theorem paired (k : Nat) :
    let x := issued k true
    let y := frame x 12288
    y=issued k false ∧
    (∀ j ≥ -20, y j=Channel.flipAt x (-10) j) ∧
    ∀ n, upper (frame x (24576*n))=pace 0x02e (pair 3 0) n ∧
         upper (frame y (24576*n))=pace 0x76d (pair 3 0) n := by
  have eq : frame (issued k true) 12288=issued k false := by
    rw [issued,issued,← add,show writeTime k true+12288=writeTime k false by
      unfold writeTime before;simp]
  dsimp only
  rw [eq]
  exact ⟨rfl,(launched k false).agree (launched k true).invert,fun n =>
    ⟨(launched k true).exec n,(launched k false).exec n⟩⟩

theorem diagnostic (k n : Nat) (b : Bool) :
    let h := frame (pre k b) 1536
    let t := 24576*(16*n)
    let x := frame h t
    let y := frame (Channel.flipAt h (-10)) t
    let p := frame x 24576
    let q := frame y 24576
    upper x = upper y ∧ x (-10) = b ∧ y (-10) = !b ∧
    (∀ j, p (target j)≠q (target j)) ∧
    frame p 26 (-20)=b ∧ frame q 26 (-20)= !b ∧
    ∀ j, frame (Channel.flipAt p (target j)) 26 (-20) =
      (frame p 26 (-20) ^^ decide (j=b)) := by
  have a := (generated k b).2.2.2.2.2
  have c := a.returns n
  have d := a.invert.returns n
  dsimp only
  refine ⟨c.initial.1.trans d.initial.1.symm,c.source,d.source,?_,
    c.probe.2.1.trans c.source,d.probe.2.1.trans d.source,?_⟩
  · intro j
    rw [c.write,d.write,c.source,d.source]
    have eq := (c.invert.agree d) (target j) (by cases j <;> decide)
    rw [Channel.flipAt,if_neg (show target j≠ -10 by cases j <;> decide)] at eq
    rw [eq]
    exact (show ∀ a b j : Bool,
      (a ^^ decide (j=b)) ≠ (a ^^ decide (j=(!b))) by decide) _ _ _
  intro j
  rw [c.one_site,c.source]

/-- The reread occurs with a fixed two-site right context. -/
theorem Ready.guard (h : Ready x b) :
    let y := frame (frame x 24576) 26
    y (-18)=true ∧ y (-19)=false ∧ y (-20)=b := by
  have z := view (h.written.after 2) 2 2 (by decide)
  rw [← add] at z
  exact ⟨z.trans (by cases b <;> decide +kernel),h.probe.2.2,h.probe.2.1.trans h.source⟩

theorem two (a : x (-18)=true) (m : x (-19)=false) :
    frame x 1 (-21) = (x (-21) ^^ x (-20)) ∧
    frame x 2 (-22) = (x (-22) ^^ x (-21) ^^ !x (-20)) := by
  refine ⟨(next_cell m).1,?_⟩
  change ((x (-22) ^^ (x (-21) || x (-20))) ^^
    ((x (-21) ^^ (x (-20) || x (-19))) || (x (-20) ^^ (x (-19) || x (-18))))) = _
  rw [a,m]
  exact (show ∀ p q r : Bool,
    ((p ^^ (q || r)) ^^ ((q ^^ (r || false)) || (r ^^ (false || true)))) =
      (p ^^ q ^^ !r) by decide) _ _ _

theorem two_changed (a : x (-18)=true) (m : x (-19)=false) :
    let z := Channel.flipAt x (-20)
    frame x 1 (-21) ≠ frame z 1 (-21) ∧ frame x 2 (-22) ≠ frame z 2 (-22) := by
  let z := Channel.flipAt x (-20)
  obtain ⟨e,f⟩ := two a m
  obtain ⟨p,q⟩ := two (x:=z) (by simp [z,Channel.flipAt,a]) (by simp [z,Channel.flipAt,m])
  change frame x 1 (-21) ≠ frame z 1 (-21) ∧ frame x 2 (-22) ≠ frame z 2 (-22)
  rw [e,f,p,q]
  simp [z,Channel.flipAt]

end Rule30.Ruler.Tapped.Six.Route
