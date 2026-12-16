import Rule30.PentaTollEastStrikeGridFifoGrowthTape
import Rule30.PentaTollEastStrikeGridFifoWarm

/-! Fixed backgrounds and detector for a growing, mixed cyclic-tag tape.
The literal head comes from three fixed sites. The first generated symbol
takes between one and seven slots. All remaining steps take one slot. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Growth
open Uniform (atSlot job)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 680

def clock (w : List Bool) (k : Nat) :=
  if k≤w.length then k else (job w).size+(k-w.length-1)
def row (w : List Bool) (k : Nat) := atSlot w (clock w k)
def read (x : Row) := if x (-1) then x (-16) else x 7

variable {x : Row} {w : List Bool} {a : Table} {k j : Nat}

theorem duration (w : List Bool) (k : Nat) :
    clock w k<clock w (k+1) ∧ clock w (k+1)≤clock w k+7 ∧
      (k≠w.length → clock w (k+1)=clock w k+1) := by
  have h := Uniform.bound w
  rw [clock,clock]
  split <;> split <;> omega

theorem sound (x : Row) (h : Routing.Op.LeftEq x Anchor.stock) (d : Nat) :
    run x (524288*d) (-16)=bit (d+1) := by
  have z : ∀i : Fin 7,HiddenTile.Siren.field (2*i.val) 72=bit (i.val+1) := by decide +kernel
  rw [Anchor.field h _ _ (by decide),show (88:Int)+(-16)=72 by decide,
    HiddenTile.Siren.same (s:=2*(d%7)) (by omega)]
  have e : HiddenTile.Siren.field (2*(d%7)) 72=bit (d%7+1) := z ⟨d%7,by omega⟩
  rw [e,bit,bit,show (d%7+1)%7=(d+1)%7 by omega]

theorem marked (h : ∀i,i<8 → x i=Uniform.encoding.row w i) (l : w.length<k) :
    let y := run x (524288*clock w k)
    y (-1)=true ∧ y (-16)=source w k := by
  rw [Uniform.built] at h
  have s := Warm.done (Uniform.valid w) h
  dsimp only
  rw [clock,if_neg (by omega),Nat.mul_add,run_add,source,dif_neg (by omega)]
  exact ⟨Anchor.high s _,(sound _ s _).trans (by rw [show k-w.length-1+1=k-w.length by omega])⟩

theorem warm (h : ∀i,i<8 → x i=Uniform.encoding.row w i) (g : tape a w k≠[]) :
    read (run x (524288*clock w k))=(tape a w k).headD false := by
  rw [read,front g]
  by_cases l : k≤w.length
  · have e := Uniform.bound w
    rw [Uniform.built] at h
    have a := Warm.runs (Uniform.valid w) h (show k≤(job w).size by omega)
    have b := a.base (-1) (by decide)
    rw [Spool.Job.stock,show (job w).size-k=(job w).size-(k+1)+1 by omega,Spool.roll] at b
    rw [clock,if_pos l,if_neg (Bool.eq_false_iff.mp (b.trans (Uniform.pin _ _))),
      show (7:Int)=↑(7:Nat) by rfl,Stem.sample a _ (by decide)]
    rw [show (job w).state k=Cyclic.state w k by rfl,Cyclic.head]
    by_cases f : k<w.length
    · rw [Cyclic.before f,List.headD_cons,source,dif_pos f]
    have t := onTape g (show w.length≤k by omega)
    rw [Cyclic.headAfter (by omega),Cyclic.fixed (by omega),t,source,dif_neg f,
      Nat.sub_eq_zero_of_le l]
    rfl
  have t := marked h (show w.length<k by omega)
  exact (if_pos t.1).trans t.2

theorem head (g : tape a w k≠[]) : read (row w k)=(tape a w k).headD false :=
  warm (x:=Uniform.encoding.row w) (fun _ _ => rfl) g

theorem original (w : List Bool) (k : Nat) (l : k≤w.length) : row w k=atSlot w k := by
  rw [row,clock,if_pos l]

theorem safe (g : tape a w k≠[]) (d : Nat)
    (l : d<524288*(clock w (k+1)-clock w k)) :
    ¬Plate.alarm.fires (run (row w k) d) := by
  rw [row,Uniform.atSlot,←run_add,Uniform.exactTimes]
  rintro ⟨j,_,e,z⟩
  by_cases u : k<w.length
  · rw [clock,if_pos (show k+1≤w.length by omega),clock,if_pos (by omega)] at l
    rw [clock,if_pos (by omega)] at e
    have := (Cyclic.empty _ _).mp z
    omega
  have f := onTape g (show w.length≤k by omega)
  have t := ((Cyclic.empty _ _).mp z).2
  rw [f] at t
  contradiction

theorem next (w : List Bool) (k : Nat) :
    run (row w k) (524288*(clock w (k+1)-clock w k))=row w (k+1) := by
  have h := (duration w k).1
  rw [row,row,Uniform.atSlot,Uniform.atSlot,←run_add,←Nat.mul_add,Nat.add_sub_of_le (by omega)]

def simulation (a : Table) : Simulation (@CTS.next (program a)) (@CTS.halted (program a)) Plate.alarm where
  Rel c x := ∃w k,(k≤w.length ∨ Cyclic.flag w w.length=true) ∧ c=config a k (tape a w k) ∧ x=row w k
  finish := by
    rintro _ _ ⟨w,k,l,rfl,rfl⟩ (h : tape a w k=[])
    have e := (empty _ _ _).mp h
    have d : k≤w.length := l.resolve_right (Bool.eq_false_iff.mp e.2)
    refine ⟨69537,?_⟩
    rw [original _ _ d,Uniform.atSlot,←run_add,Uniform.exactTimes]
    exact ⟨k,Nat.lt_of_le_of_lt d (Uniform.bound w).1,rfl,(status _ _ _).mp h⟩
  advance := by
    rintro _ _ ⟨w,k,_,rfl,rfl⟩ (h : tape a w k≠[])
    have b := (duration w k).1
    have t : Cyclic.tape w k≠[] := fun e => h ((status _ _ _).mpr e)
    exact ⟨524288*(clock w (k+1)-clock w k),by omega,
      ⟨w,k+1,Uniform.allowed t,advance h,next w k⟩,safe h⟩

def certificate (a : Table) : CTS.Certificate (program a) where
  encoding := Uniform.encoding
  detector := Plate.alarm
  sim := simulation a
  init w := by
    refine ⟨w,0,.inl (Nat.zero_le _),?_,?_⟩
    · rw [start,CTS.initial,config,CTS.Config.mk.injEq]
      exact ⟨Fin.ext (by simp [phase]),rfl⟩
    rw [original _ _ (Nat.zero_le _)]
    rfl

theorem correct (a : Table) (w : List Bool) :
    Halts CTS.next CTS.halted (CTS.initial (program a) w) ↔ Plate.alarm.eventually (Uniform.encoding.row w) :=
  (certificate a).correct w

theorem firstReport (a : Table) (w : List Bool) (t : Nat) :
    Plate.alarm.fires (run (Uniform.encoding.row w) t) ↔
      tape a w w.length=[] ∧ ∃k,w.length≤k ∧ k<(job w).size ∧ t=524288*k+69537 := by
  rw [Uniform.criterion,empty,Cyclic.flag,decide_eq_false_iff_not]
  simp

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Growth
