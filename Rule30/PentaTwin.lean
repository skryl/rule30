import Rule30.PentaTwinCycle

/-! A double scan with constant output arity advances any two-counter
instruction. The only report is a fixed last symbol after the first scan
of a halted state. Halted states still advance with the same timing. -/
namespace Rule30.Penta.Twin
set_option Elab.async false
open Counter (Program)
variable {Q : Type}

def fill (h : Nat) (w : List Cell) : Lane :=
  w.map some ++ List.replicate (h - (w.length+1)) none

def input (p : Program Q) (s : Two.Config Q) (h : Nat) :=
  full (label p s.pc) (fill h (half s false)) (fill h (half s true))

theorem filled (s : Two.Config Q) (h : Nat) (e : 2^s.x+2^s.y+3 ≤ h) (b : Bool) :
    Valid s h b (fill h (half s b)) := by
  constructor
  · have f := (Counter.width b s.x).1
    have g := (Counter.width b s.y).1
    have a : (half s b).length+1 ≤ h := by
      cases b <;> simp [half,part,run] at * <;> omega
    rw [fill,List.length_append,List.length_map,List.length_replicate]
    omega
  · rw [fill,erase.append]
    simp [erase,List.filterMap_replicate]
    exact List.filterMap_some

theorem ready (p : Program Q) (s : Two.Config Q) (h : Nat) (e : 2^s.x+2^s.y+3 ≤ h) :
    Ready p s h (input p s h) := ⟨_,_,filled s h e false,filled s h e true,rfl⟩

theorem stage_last (p : Program Q) (s : Two.Config Q) (a b : List Packet) :
    (stage (label p s.pc) (flag s (p s.pc)) a b).getLast? = some alarm ↔ Two.stopped p s := by
  rw [stage,List.getLast?_concat]
  simp only [alarm,Option.some.injEq,Symbol.answer.injEq,label_none,Two.stopped]
  exact ⟨fun h => h.1,fun h => ⟨h,by rw [h];rfl⟩⟩

theorem Ready.step {p : Program Q} {s : Two.Config Q} {h : Nat} {u : Word Q}
    (r : Ready p s h u) :
    ∃ v w, Plain (controller p) h u v ∧ Global (controller p) h v w ∧
      Ready p (Two.step p s) (4*h) w ∧ (v.getLast?=some alarm ↔ Two.stopped p s) ∧
      (alarm ∈ v ↔ Two.stopped p s) := by
  obtain ⟨x,y,⟨hx,ex⟩,⟨hy,ey⟩,rfl⟩ := r
  obtain ⟨a,b⟩ := crosses p s
  rw [←ex,←inst_label p s.pc] at a
  rw [←ey,←inst_label p s.pc] at b
  obtain ⟨v,hv,ev,av⟩ := lift a
  obtain ⟨w,hw,ew,bw⟩ := lift b
  rw [inst_label] at av bw
  have f := first hx hy av bw
  have g := second (h:=h) p (label p s.pc) (flag s (p s.pc)) (a:=v) (b:=w)
    (by omega) (by omega)
  rw [select] at g
  refine ⟨_,_,f,g,⟨_,_,⟨?_,?_⟩,⟨?_,?_⟩,rfl⟩,stage_last p s v w,stage_alarm p s v w⟩
  · simp only [leftLane,List.length_append,unpack_length,List.length_cons,List.length_nil]
    omega
  · rw [leftLane,erase.append,ev]
    exact List.append_nil _
  · simp only [rightLane,List.length_append,unpack_length,List.length_cons,List.length_nil]
    omega
  · rw [rightLane,erase.append,ew]
    exact List.nil_append _

end Rule30.Penta.Twin
