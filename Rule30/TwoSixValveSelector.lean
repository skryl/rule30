import Rule30.TwoSixValveComplete

/-!
At each instruction boundary the reference header is back at its
initial phase. The same twelve relative launch dates work forever.
Changing just the selector site at launch changes the register being
tested. Both replies drive the existing continuation without changing
its instruction, digit width, address or elapsed-time correction.
-/
namespace Rule30.Two.Six.Valve
open Ray (Table)
open Ray.Field (Board Calibrated)
open Packet (evolve)
open Log (Holds legal address)

variable {s : Board}

theorem cycle (r : Head s) : evolve (image s.row) 256=image s.row := by
  obtain ⟨k,h⟩ := r
  rw [h,add,Nat.add_comm,←add,show evolve 65536 256=65536 by decide +kernel]

theorem turns (r : Head s) (j : Nat) : evolve (image s.row) (256*j)=image s.row := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.mul_succ,←add,ih,cycle r]

theorem maintain {w v : List Nat} {o : Nat} (h : Holds s o w) (r : Head s)
    (b : 8≤address o w.length) (l : legal v) :
    image (Log.send s o v).row=image s.row := by
  induction v generalizing s w with
  | nil => rfl
  | cons d v ih =>
    obtain ⟨u,t⟩ := Log.legal_cons.mp l
    have a : 8≤address o (w++[d]).length := by
      simp only [List.length_append,List.length_singleton];unfold address at *;omega
    have e : 256 ∣ Log.delay s o d := by
      simp only [Log.delay,h.limit]
      exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 b) _
    rw [Log.send_cons,ih (h.write u) (r.after h.good _) a t,Log.write,shifted h.good]
    obtain ⟨k,q⟩ := e
    rw [q,turns r]

variable {m : Nat} (p : Table m) (c : Ray.State m) (n : Nat)

theorem stable : image (here p c n).row=image (here p c 0).row := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := ready p c n
    obtain ⟨w,_,a⟩ := h.data.old
    rw [←advance,dispatch_eq h (available p c n),h.dispatch,h.data.advance]
    refine (maintain a (available p c n) ?_ (h.data.ok.step p).raw).trans ih
    have q : 3≤Ray.ROM.span m := by unfold Ray.ROM.span;omega
    have t := Nat.mul_le_mul_right (m+1) q
    have z := h.data.ok.1
    simp only [address,Ray.ROM.length,Log.raw,Log.labels,List.length_append,List.length_replicate]
    omega

theorem schedule (d : Nat) (x : Bool) :
    seek (here p c n) d x=seek (here p c 0) d x := by unfold seek;rw [stable p c n]

def value (u : Ray.State m) (y : Bool) := decide ((if y then u.x else u.y)=0)

theorem register (u : Ray.State m) (y : Bool) :
    zero (digit (Prime.pack u.x u.y) 0) y=value u y := by
  obtain ⟨a,b⟩ := Six.first u.x u.y
  cases y <;> simp [zero,value,Ne,a,b]

theorem actual :
    let u := iterateSource (Two.step p) c n
    (signal (here p c n) m).row (-2)=value u (Ray.selects (p u.pc)) := by
  obtain ⟨a,b,_⟩ := Finite.record p c n
  rw [launch]
  dsimp only
  rw [a,b,register]

def pin (s : Board) (b : Bool) : Board := ⟨force s.row (-1) b,s.width⟩

private theorem pair : ∀ d : Fin 6, ∀ x : Bool, (code d.val x).testBit 0=true ∧
    (code d.val x).testBit 1=x := by decide +kernel

theorem wires {d : Nat} {x : Bool} (g : d<6) (a : Calibrated s)
    (e : image s.row=code d x) : s.row (-2)=true ∧ s.row (-1)=x := by
  have u := pair ⟨d,g⟩ x
  change (code d x).testBit 0=true ∧ (code d x).testBit 1=x at u
  rw [←e,encoded a,encoded a] at u
  exact u

theorem safe (a : Calibrated s) (e : s.row (-2)=true) (y : Bool) :
    Calibrated (pin s y) := by
  obtain ⟨j,h⟩ := a.head
  obtain ⟨k,l,u⟩ := a.endAt
  have f : k≤ -2 := Int.le_of_not_gt (fun r => Bool.noConfusion (e.symm.trans (u.2 _ r)))
  refine ⟨⟨j,?_⟩,k,l,?_,?_⟩
  · intro i b
    simp only [pin,force,if_neg (by omega : ¬i= -1)]
    exact h i b
  · simp only [pin,force,if_neg (by omega : ¬k= -1)]
    exact u.1
  intro i b
  simp only [pin,force,if_neg (by omega : ¬i= -1)]
  exact u.2 i b

theorem difference (s : Board) (x y : Bool) (h : s.row (-1)=x) (j : Int) :
    (pin s y).row j≠s.row j ↔ j= -1 ∧ y≠x := by
  by_cases e : j= -1 <;> simp [e,pin,force,h]

def armed (s : Board) (m : Nat) := s.after ((plan s m).elapsed-77)

theorem controlled (y : Bool) :
    let u := iterateSource (Two.step p) c n
    let s := here p c n
    let w := armed s m
    let v := (pin w y).after 77
    (∀ j, (pin w y).row j≠w.row j ↔ j= -1 ∧ y≠Ray.selects (p u.pc)) ∧
      v.row (-2)=value u y ∧
      Report (plan s m) v (choose u.pc (p u.pc) (value u y)).1 := by
  let u := iterateSource (Two.step p) c n
  let z := iterateSource (Finite.step p) (Finite.initial c) n
  let d := Six.data z.2 0
  let x := Ray.selects (p u.pc)
  let s := here p c n
  have h : Log.Loaded s p z := ready p c n
  have a := Log.calibration_at h
  have r : Head s := available p c n
  have g : d<6 := h.data.ok.2 0
  obtain ⟨l,e,_⟩ := Finite.record p c n
  have w : armed s m=arm s d x := by
    rw [armed,info h]
    simp only [ticks,Nat.add_sub_cancel]
    change s.after (seek s d (Ray.selects (p z.1)))=_
    rw [show z.1=u.pc from l]
    rfl
  have b : Calibrated (armed s m) := a.after _
  have k : image (armed s m).row=code d x := by rw [w];exact packet r a g _
  obtain ⟨j,f⟩ := wires g b k
  have t : ((pin (armed s m) y).after 77).row (-2)=value u y := by
    rw [w]
    simp only [Board.after,pin,Ruler.frame,show (-2:Int)+↑(77:Nat)=75 by decide]
    rw [axis r a g,show d=digit (Prime.pack u.x u.y) 0 from congrFun e 0,register]
  refine ⟨difference _ _ _ f,t,?_⟩
  have q := report (plan s m) ((safe b j y).after 77) (fits h r)
  have i : (plan s m).pick ((pin (armed s m) y).after 77)=choose u.pc (p u.pc) (value u y) := by
    rw [Plan.pick,t,info h]
    simp only [show z.1=u.pc from l]
  rw [i] at q
  exact q

end Rule30.Two.Six.Valve
