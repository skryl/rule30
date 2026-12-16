import Rule30.PentaTollEastStrikeGridFifoAppend

/-! A one-cell control for arbitrarily long queues. Fix an unread tail.
The head and any finite eastern patch vary within one Encoding.
The first high appends a pair before all the remaining symbols are
removed. This pair then supplies the two recurring packet states. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Append
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 650

theorem shared (p : List Bool) (a b : Bool) : plan (a::p)=plan (b::p) := by
  funext k
  simp [plan,Stem.plan]

theorem packet (p : List Bool) (a : Bool) :
    state (a::p) 0=Stem.packet a false := by
  simp [state,seen]

def mounted (p v : List Bool) :=
  controller.row (plan (false::p)) (Stem.packet (v.headD false) false) v.tail

def base (r : Row) (n w : Nat) (f : List Bool → Row) : Encoding :=
  let make := fun m => Diagonal.Packets.Spatial.encode r n w (8+m) f
  {make 0 with data := fun u => (make u.tail.length).data u}

theorem baseRow (r : Row) (n w : Nat) (f : List Bool → Row) (u : List Bool) :
    (base r n w f).row u=(Diagonal.Packets.Spatial.encode r n w (8+u.tail.length) f).row u := rfl

def family (p : List Bool) : Encoding :=
  base (controller.row (plan (false::p)) (Stem.packet false false) [])
    (524288*((false::p).length+1)) (1048576*((false::p).length+1)) (mounted p)

theorem allRows (p u : List Bool) : (family p).row u=mounted p u := by
  have h : controller.Returns (plan (false::p)) (state (false::p) 0) :=
    fun k => (runs (p:=false::p) (controller.seed (plan (false::p)) (state (false::p) 0) []) k).base
  rw [packet] at h
  have d := controller.determined (Stem.repeats (false::p)) h
  rw [family,baseRow]
  apply d.encoded (m:=8+u.tail.length) (f:=mounted p) u
  · intro j l
    rw [mounted,Controller.row,Controller.row,if_pos l,if_pos l]
  intro j l
  rw [mounted,Controller.row,if_neg (by omega),if_neg (by omega),List.getElem?_eq_none (by omega)]
  rfl

theorem realized (p u : List Bool) (a : Bool) :
    (family p).row (a::u)=(install (a::p)).row u := by
  rw [allRows,mounted,built,packet,shared p a false]
  rfl

theorem difference (p u : List Bool) (j : Int) :
    (family p).row (false::u) j≠(family p).row (true::u) j ↔ j=7 := by
  rw [realized,realized,built,built,packet,packet,shared p true false,Controller.row,Controller.row]
  by_cases l : j<0
  · simp [l,show j≠7 by omega]
  by_cases g : j<8
  · rw [if_neg l,if_neg l,if_pos g,if_pos g]
    have a : ∀i : Fin 8,
        ((Two.Feedback.Five.packet (Stem.packet false false)).testBit i.val≠
         (Two.Feedback.Five.packet (Stem.packet true false)).testBit i.val ↔ i.val=7) :=
      by decide +kernel
    exact (a ⟨j.toNat,by omega⟩).trans (by change j.toNat=7 ↔ j=7;omega)
  simp [l,g,show j≠7 by omega]

theorem immediate (p : List Bool) :
    queue (true::p) 1=p++[true,true] ∧ queue (false::p) 1=p := by
  have a := congrArg Prod.snd (law (true::p) 0)
  have b := congrArg Prod.snd (law (false::p) 0)
  have h (v : List Bool) : queue v 0=v := (Prod.mk.inj (initial v)).2
  simp [h,seen,pop] at a b
  exact ⟨a,b⟩

/-- Each intervening original head is the same on both orbits.
The high at the first boundary has already generated a pair. -/
theorem delayed (p u : List Bool) (j : Nat) (l : j<p.length) :
    let y := run ((family p).row (true::u)) (524288*(j+1))
    let z := run ((family p).row (false::u)) (524288*(j+1))
    y 7=p[j] ∧ z 7=p[j] ∧ y 2=true ∧ queue (true::p) (j+1)=p.drop j++[true,true] := by
  dsimp only
  rw [realized,realized]
  have f := front (k:=j+1) (p:=true::p) u (by simp [l])
  have g := front (k:=j+1) (p:=false::p) u (by simp [l])
  have a := appended (k:=0) (p:=true::p) (by simp) rfl (j+1)
    (Nat.succ_pos _) (by simp;omega)
  exact ⟨f.1,g.1,f.2.trans a.1,a.2⟩

/-- After an arbitrary delay, both physical heads of the generated
pair return forever. Site 2 distinguishes the pair and singleton. -/
theorem recurring (p u : List Bool) (n : Nat) :
    let x := (family p).row (true::u)
    let k := p.length+1+2*n
    let y := run x (524288*k)
    let z := run x (524288*(k+1))
    y 7=true ∧ y 2=true ∧ z 7=true ∧ z 2=false := by
  dsimp only
  rw [realized]
  have h : state (true::p) (p.length+1+2*n)=Closed.packet 3 := by
    rw [state,dif_neg (by simp),complete (by simp),post,List.length_cons,
      Nat.add_sub_cancel_left,show (true::p).any id=true by simp,(Closed.alive _).2]
  have g : state (true::p) (p.length+1+2*n+1)=Closed.packet 1 := by
    rw [state,dif_neg (by simp;omega),complete (by simp;omega),post,List.length_cons,
      show p.length+1+2*n+1-(p.length+1)+1=2*(n+1) by omega,
      show (true::p).any id=true by simp,(Closed.alive _).1]
  have a := runs (seed (true::p) u) (p.length+1+2*n)
  have b := runs (seed (true::p) u) (p.length+1+2*n+1)
  rw [h] at a
  rw [g] at b
  exact ⟨Stem.sample a 7 (by decide),Stem.sample a 2 (by decide),
    Stem.sample b 7 (by decide),Stem.sample b 2 (by decide)⟩

theorem control (m : Nat) (u : List Bool) (t : Nat) :
    let e := family (List.replicate m false)
    (Sparse.probe (e.row (false::u)) t ↔ ∃n,t=524288*(m+n)+594803) ∧
      ¬Sparse.probe (e.row (true::u)) t := by
  dsimp only
  rw [realized,realized,exactTimes,exactTimes]
  have a : (List.replicate m false).any id=false := by
    rw [List.any_eq_false]
    intro b l
    rw [(List.mem_replicate.mp l).2]
    decide
  simp [a,show ∀n,524288*(m+1+n)+70515=524288*(m+n)+594803 by intro n;omega]

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Append
