import Rule30.FreshNetwork

/-!
The first expansion already feeds a recurrent bank on the same
unmodified row. The first arrival is at tick 9. The bank starts
at tick 168 and executes every 256 ticks thereafter.
-/
namespace Rule30.Rotor.Fresh.Demo
open Ruler Retain Diagonal

private def E (w : Nat) := w ^^^ ((w >>> 1) ||| (w >>> 2))
private def iter (w : Nat) : Nat → Nat
  | 0 => w
  | n+1 => iter (E w) n

private def Tracks (x : Row) (w : Nat) := ∀ i : Nat, x (-19+i)=w.testBit i

variable {x y : Row} {w : Nat}

private theorem initial : Tracks start drive := by
  intro i
  by_cases lo : i<19
  · rw [start,if_pos (by omega),ground,pattern,show ((-19+(i:Int))%19).toNat=i by omega]
  rw [start,if_neg (by omega)]
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show drive<2^19 by decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))).symm

private theorem Tracks.after (e : Tracks x w) (n : Nat) :
    Tracks (frame x n) (iter w n) := by
  induction n generalizing x w with
  | zero => rw [origin,iter];exact e
  | succ n ih =>
    rw [iter,Nat.add_comm,add]
    apply ih
    intro i
    rw [tick,E,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftRight,
        Nat.testBit_shiftRight,show -19+(i:Int)+1= -19+↑(1+i:Nat) by omega,
        show -19+(i:Int)+2= -19+↑(2+i:Nat) by omega,e,e,e]

theorem received : First start (-17) 9 := by
  have same (n : Fin 9) : (iter drive n.val).testBit 2=(rounds drive n.val).testBit 2 := by
    decide +revert +kernel
  constructor
  · intro n h
    rw [ground,iterate_ring,pattern]
    exact (initial.after n 2).trans (same ⟨n,h⟩)
  rw [ground,iterate_ring,pattern,show frame start 9 (-17)=_ from initial.after 9 2]
  decide +kernel

theorem arrival_bits :
    pairAt start 1 7=(false,true) ∧ ref 1 7=(true,true) ∧
    pairAt start 1 8=(true,true) ∧ ref 1 8=(false,true) := by
  rw [ref,cells,cells,cells,cells,ground,iterate_ring,iterate_ring]
  change (frame start 8 (-15),frame start 8 (-14))=_ ∧ _ ∧
    (frame start 9 (-17),frame start 9 (-16))=_ ∧ _
  rw [show frame start 8 (-15)=_ from initial.after 8 4,
      show frame start 8 (-14)=_ from initial.after 8 5,
      show frame start 9 (-17)=_ from initial.after 9 2,
      show frame start 9 (-16)=_ from initial.after 9 3]
  decide +kernel

theorem crossed : Cross 0 7 := by
  constructor
  · intro m l;rw [show m=0 by omega];decide +kernel
  change 8<(word 1).length
  by_cases e : (word 1).length≤8
  · have h := (physical 1).tail _ e
    rw [arrival_bits.2.2.1,arrival_bits.2.2.2] at h
    exact False.elim ((show (true,true)≠(false,true) by decide) h)
  omega

private theorem stop : pairAt start 1 9=ref 1 9 := by
  rw [ref,cells,cells,ground,iterate_ring]
  change (frame start 10 (-19),frame start 10 (-18))=_
  rw [show frame start 10 (-19)=_ from initial.after 10 0,
      show frame start 10 (-18)=_ from initial.after 10 1]
  decide +kernel

def expanded : List Digit :=
  [(true,false),(true,true),(false,true),(true,true),(true,true),
    (true,true),(false,true),(false,true),(true,true)]

theorem expansion : word 1=expanded := by
  have q : Tail (pairAt start 1) (ref 1) 9 := by
    intro i hi
    induction hi with
    | refl => exact stop
    | @step i l ih =>
      rw [relay,one _ (by omega),ih]
      exact (relay _ _ _).symm
  have l := (physical _).least _ q
  have r : 8<(word 1).length := crossed.crossed
  apply List.ext_getElem (by change (word 1).length=9;omega)
  intro i hi h
  change i<9 at h
  rw [← (physical 1).inside hi,cells]
  have eq (k : Fin 9) :
      ((iter drive (1+k.val)).testBit (18-2*k.val),
        (iter drive (1+k.val)).testBit (19-2*k.val))=expanded[k.val]'(k.isLt) := by
    decide +revert +kernel
  rw [show -2*(i:Int)-1= -19+↑(18-2*i:Nat) by omega,
      show -2*(i:Int)= -19+↑(19-2*i:Nat) by omega,
      initial.after _ _,initial.after _ _]
  exact eq ⟨i,h⟩

def program := 0x7b97
def Ready (x : Row) := ∀ k : Nat, x (-15+k)=program.testBit k

private theorem Tracks.ready (h : Tracks x w) (e : w >>> 4=program) : Ready x := by
  intro k
  rw [show -15+(k:Int)= -19+↑(4+k:Nat) by omega,h,← Nat.testBit_shiftRight,e]

private def code (x : Row) :=
  8*(x (-16)).toNat+4*(x (-17)).toNat+2*(x (-18)).toNat+(x (-19)).toNat

private theorem pack (e : Ready x) :
    Tracks x (0x7b970+code x) ∧ code x<16 := by
  have f (a b c d : Bool) :
      let i := 8*a.toNat+4*b.toNat+2*c.toNat+d.toNat
      let r := 0x7b970+i
      r.testBit 3=a ∧ r.testBit 2=b ∧ r.testBit 1=c ∧ r.testBit 0=d ∧
      r >>> 4=program ∧ i<16 := by decide +revert +kernel
  obtain ⟨a,b,c,d,u,v⟩ := f (x (-16)) (x (-17)) (x (-18)) (x (-19))
  refine ⟨?_,v⟩
  intro k
  by_cases lo : k<4
  · rcases (show k=0 ∨ k=1 ∨ k=2 ∨ k=3 by omega) with rfl|rfl|rfl|rfl
    · exact d.symm
    · exact c.symm
    · exact b.symm
    · exact a.symm
  rw [show -19+(k:Int)= -15+↑(k-4:Nat) by omega,e,← u,Nat.testBit_shiftRight,
    show 4+(k-4)=k by omega]
  rfl

structure Live where
  data : Triple
  target : Bool
  deriving DecidableEq, Repr

def peek (x : Row) := Live.mk (reg x (-16)) (x (-19))

def Trace (f : Nat → Live) : Prop :=
  let z := f 0
  let a := f 104
  let b := f 113
  let c := f 139
  let d := f 214
  let e := f 244
  let q := f 256
  a.data=z.data.read ∧ a.target=(z.target ^^ z.data.selected) ∧
  b.data.low=a.data.low ∧
  c.data.high=(b.data.high ^^ !b.data.low) ∧ c.target=(b.target ^^ b.data.low) ∧
  e.data=d.data.write ∧ q.data=e.data ∧
  q.data=⟨!z.data.addr,z.data.low,z.data.high ^^ z.data.addr ^^ z.data.low⟩

instance (f : Nat → Live) : Decidable (Trace f) := by unfold Trace;infer_instance

private def obs (w : Nat) :=
  Live.mk ⟨w.testBit 3,w.testBit 2,w.testBit 1⟩ (w.testBit 0)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
private theorem check : ∀ i : Fin 16,
    let w := 0x7b970+i.val
    (iter w 256) >>> 4=program ∧ Trace (fun t => obs (iter w t)) := by
  decide +kernel

theorem ready : Ready (frame start 168) := (initial.after 168).ready (by decide +kernel)

theorem Ready.later (e : Ready x) (m : Nat) : Ready (frame x (256*m)) := by
  induction m with
  | zero => rwa [Nat.mul_zero,origin]
  | succ m ih =>
    rw [Nat.mul_succ,add]
    obtain ⟨h,l⟩ := pack ih
    exact (h.after 256).ready (check ⟨_,l⟩).1

theorem Ready.trace (e : Ready x) : Trace (fun t => peek (frame x t)) := by
  obtain ⟨h,l⟩ := pack e
  have eq : (fun t => peek (frame x t))=(fun t => obs (iter (0x7b970+code x) t)) := by
    funext t
    have a := h.after t
    exact congrArg (fun row : Nat → Bool =>
      Live.mk ⟨row 3,row 2,row 1⟩ (row 0)) (funext a)
  rw [eq]
  exact (check ⟨_,l⟩).2

theorem Ready.control (e : Ready x) :
    frame x 256 (-16)=(!x (-16)) ∧ frame x 256 (-17)=x (-17) ∧
    frame x 113 (-17)=(x (-17) ^^ !x (-16)) ∧
    (frame x 113 (-18) ^^ frame x 139 (-18))=(!frame x 113 (-17)) ∧
    (frame x 113 (-19) ^^ frame x 139 (-19))=frame x 113 (-17) := by
  have h := e.trace
  dsimp only [Trace,origin] at h
  obtain ⟨a,_,v,b,c,_,_,q⟩ := h
  have addr := congrArg Triple.addr q
  have lo := congrArg Triple.low q
  have low := congrArg Triple.low a
  simp only [peek,reg,Triple.read] at addr lo low v b c
  refine ⟨addr,lo,v.trans low,?_,?_⟩
  · change (frame x 113 (-18) ^^ frame x 139 (-18))=_
    rw [show frame x 139 (-18)=_ from b];simp
  rw [c];simp

theorem Ready.gap (e : Ready x) (same : Above y (frame x 244) (-16)) :
    reg (frame y 12) (-16)=reg y (-16) ∧ Ready (frame y 12) := by
  obtain ⟨z,a,b⟩ := realize x y (-16) 244
  have v : Ready z := fun k => (a _ (by omega)).trans (e _)
  have c := (a.after 244).thenEq same.symm
  have r := c.simple b 12
  rw [← add,show 244+12=256 by rfl] at r
  have f : reg (frame z 256) (-16)=reg (frame z 244) (-16) :=
    v.trace.2.2.2.2.2.2.1
  have q := same.after 12
  rw [← add,show 244+12=256 by rfl] at q
  exact ⟨r.symm.trans (f.trans b),fun k =>
    (q _ (by omega)).trans (e.later 1 _)⟩

def date (m : Nat) := 168+256*m

def burst (m : Nat) := frame start (date m)

def other (m : Nat) := alternate start (-17) 9 (date m)

def change (x : Row) (j : Int) := frame x 113 j ^^ frame x 139 j

theorem running (m : Nat) : Ready (burst m) := by
  rw [burst,date,add];exact ready.later m

theorem pair (m : Nat) : Ready (other m) ∧ Rightmost (other m) (burst m) (-17) := by
  have z := received.persistent (n:=date m) (by unfold date;omega)
  exact ⟨fun k => (z.2 _ (by omega)).trans (running m k),z⟩

theorem next (m : Nat) : burst (m+1)=frame (burst m) 256 := by
  rw [burst,burst,date,date,Nat.mul_succ,← Nat.add_assoc,add _ (168+256*m)]

theorem stored (m : Nat) :
    burst m (-17)=false ∧ burst m (-16)=decide (m%2=1) := by
  induction m with
  | zero =>
    change frame start 168 (-17)=false ∧ frame start 168 (-16)=false
    rw [show frame start 168 (-17)=_ from initial.after 168 2,
        show frame start 168 (-16)=_ from initial.after 168 3]
    decide +kernel
  | succ m ih =>
    obtain ⟨a,b,_⟩ := (running m).control
    rw [next,b,a,ih.1,ih.2]
    exact ⟨rfl,Bool.eq_iff_iff.mpr (by simp;omega)⟩

/-- At every visit the two possible destinations alternate. Suppressing
only the very first change at -17 switches both physical write decisions
on every subsequent visit, with no adjustment of any later clock. -/
theorem routes (m : Nat) :
    let a := decide (m%2=1)
    let q := burst m
    let r := other m
    Trace (fun t => peek (frame q t)) ∧ Trace (fun t => peek (frame r t)) ∧
    q (-17)=false ∧ r (-17)=true ∧
    change q (-18)=a ∧ change q (-19)=(!a) ∧
    change r (-18)=(!a) ∧ change r (-19)=a := by
  have h := running m
  obtain ⟨p,e⟩ := pair m
  obtain ⟨lo,addr⟩ := stored m
  have l : other m (-17)=true := by
    have z := e.1
    rw [lo] at z;simpa using z
  have a := (e.2 (-16) (by decide)).trans addr
  obtain ⟨_,_,x,y,z⟩ := h.control
  obtain ⟨_,_,u,v,w⟩ := p.control
  refine ⟨h.trace,p.trace,lo,l,?_⟩
  simp only [change,y,z,v,w,x,u,lo,addr,l,a]
  simp

end Rule30.Rotor.Fresh.Demo
