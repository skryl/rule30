import Rule30.WatchFifteenCycle

/-!
The marker at the front of the payload is a live bit.
Bits 13 and 18 control its next value and the time for the step.
The result is the marker at the next crossing.
-/
namespace Rule30.Watched.Control.Fifteen

open Store

theorem transfer {x y n : Nat} (cs : List Bool) (h : Match x y (n+cs.length)) :
    Twelve.allowed cs x=Twelve.allowed cs y ∧ Match (feed cs x) (feed cs y) n := by
  induction cs generalizing x y with
  | nil => exact ⟨rfl,h⟩
  | cons c cs ih =>
    rw [List.length_cons,←Nat.add_assoc] at h
    obtain ⟨a,b⟩ := ih (h.tick c)
    rw [Twelve.allowed,Twelve.allowed,h 0 (by omega),a,feed,feed]
    exact ⟨rfl,b⟩

def offset (i : Phase) := if mark i then 0 else 7
def fire (t x : Nat) :=
  Twelve.allowed (window 0 t) x && (!clock t && (feed (window 0 t) x).testBit 0)

theorem exit {t x : Nat} (h : fire t x=true) : First (state 0 x) t := by
  simp only [fire,Bool.and_eq_true,Bool.not_eq_true'] at h
  apply (part h.1).report
  rw [alarm_iff,state,Control.center,Control.edge,zero,Nat.zero_add]
  exact h.2

theorem fire_match {x y t : Nat} (h : Match x y 9) (a : t≤8) :
    fire t x=fire t y := by
  have n : (window 0 t).length=t := by
    have b : ∀ z : Fin 9,(window 0 z.val).length=z.val := by decide +kernel
    exact b ⟨_,by omega⟩
  obtain ⟨m,g⟩ := transfer (n:=1) (window 0 t) (h.restrict (by omega))
  rw [fire,fire,m,g 0 (by decide)]

def toggler (x : Nat) := x.testBit 13 && !x.testBit 18
def reading (x : Nat) := x.testBit 0
def pace (a q : Bool) : Nat := if a then if q then 5 else 9 else 7

theorem phase_timing (i : Phase) :
    mark (advance i)=(mark i ^^ flip i) ∧ pace (flip i) (mark i)=cost i ∧
    cost i+2*(mark i).toNat=7+2*(mark (advance i)).toNat := by
  exact (show ∀ j : Phase,
    mark (advance j)=(mark j ^^ flip j) ∧ pace (flip j) (mark j)=cost j ∧
    cost j+2*(mark j).toNat=7+2*(mark (advance j)).toNat by decide +kernel) i

private def check (i : Phase) (x : Nat) :=
  (x%32768!=16332) && (reading x==mark i) && (x.testBit 3==(!mark i)) &&
  (toggler x==flip i) && fire (offset i) x &&
  (go 1 (block x)%32768!=16332)

set_option maxHeartbeats 12000000 in
private theorem include_all : ∀ i : Phase,
    (List.range (Cover.count (family i))).all (fun j =>
      decide (19≤Cover.width (family i) j) && check i (Cover.word (family i) j))=true :=
  by decide +kernel

variable {i : Phase} {x : Nat}

theorem Word.controls (h : Word i x) :
    x%32768≠16332 ∧ reading x=mark i ∧ x.testBit 3=(!mark i) ∧ toggler x=flip i ∧
    fire (offset i) x=true ∧ go 1 (block x)%32768≠16332 := by
  obtain ⟨j,l,m⟩ := h
  have z := List.all_eq_true.mp (include_all i) _ (List.mem_range.mpr l)
  simp only [check,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq] at z
  obtain ⟨n,⟨⟨⟨⟨a,b⟩,c⟩,d⟩,f⟩,g⟩ := z
  have r := Match.same m
  have v : Match (block x) (block (Cover.word (family i) j)) (15+(bits 1).length) := by
    apply (Match.same (Cover.match_start true m)).restrict
    rw [size];change 15+9*1≤Cover.width (family i) j+15;omega
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [show 32768=2^15 by decide,(r.restrict (show 15≤Cover.width (family i) j by omega)).clip]
    exact a
  · rw [reading,r 0 (by omega)]
    exact b
  · rw [r 3 (by omega)]
    exact c
  · rw [toggler,r 13 (by omega),r 18 (by omega)]
    exact d
  · rw [fire_match (r.restrict (by omega)) (by unfold offset;split <;> omega)]
    exact f
  rw [go,show 32768=2^15 by decide,(transfer _ v).2.clip]
  exact g

theorem Word.rewrite (h : Word i x) :
    reading (move i x)=(reading x ^^ toggler x) ∧
    pace (toggler x) (reading x)=cost i := by
  obtain ⟨_,a,_,b,_⟩ := h.controls
  rw [h.step.2.controls.2.1,a,b]
  exact ⟨(phase_timing i).1,(phase_timing i).2.1⟩

theorem Word.end_time (h : Word i x) : First (state 0 x) (offset i) :=
  exit h.controls.2.2.2.2.1

end Rule30.Watched.Control.Fifteen
