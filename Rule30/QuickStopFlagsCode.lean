import Rule30.QuickStopFlags
import Rule30.QuickStopMarker

/-! One fixed input schedule covers all the original and
generated commands. The alarm appears in the command interval
of each marked symbol. It is evaluated at every tick. -/
namespace Rule30.Quick.Stop.Flags
open Rotor.Front.Pair.Compass.Queue.Flare
open Grove (target program flag rack side stem fuel input home atStep base stepAt)

variable {d : Nat} {w : Tape}

def build (d : Nat) (w : Tape) : Plan := ⟨d,List.replicate (base d) false++w⟩

def layout (v : Tape) :=
  let n := v.length/12
  build n.log2 (Grove.parse (v.drop (6*n)))

def code := Plan.code layout

def start (d : Nat) (w : Tape) := (build d w).board

def line (d : Nat) (w : Tape) := pulse (build d w).bits

def trial (d i : Nat) := 2*(base d+i)+1

def clock (j : Nat) := 22*(j/6)+3*(j%6)

def time (d : Nat) (w : Tape) (j : Nat) :=
  clock j+(memory (line d w) (2*(j/6)+1)).toNat

theorem encoded (h : w.length=2^d) : code.row (input d w)=start d w := by
  rw [code,Plan.encoded,layout]
  simp only [Grove.length _ h,show 12*2^d/12=2^d by omega,Nat.log2_two_pow]
  rw [input,show 6*2^d=(stem (2*2^d)).length by rw [Grove.stemLength];omega,
    List.drop_left,Grove.parsed]
  rfl

theorem active (d : Nat) (w : Tape) : Installed (line d w) (start d w) :=
  (build d w).active

theorem literal (d : Nat) (w : Tape) (i : Nat) :
    run (start d w) (22*(base d+i)+14) 0=bit w i := by
  rw [start,Plan.contact,bit]
  change ((List.replicate (base d) false++w)[base d+i]?).getD false=_
  rw [List.getElem?_append_right (by rw [List.length_replicate];omega),
    List.length_replicate,Nat.add_sub_cancel_left]
  rfl

theorem selected (d : Nat) (w : Tape) (k : Nat) :
    line d w k=true ↔ ∃ i,w[i]?=some true ∧ k=trial d i := by
  change (decide (k%2=1) && bit (List.replicate (base d) false++w) (k/2))=true ↔ _
  rw [Bool.and_eq_true,decide_eq_true_eq,bit_iff]
  constructor
  · rintro ⟨l,y⟩
    by_cases s : k/2<base d
    · rw [List.getElem?_append_left (by rw [List.length_replicate];omega),
        List.getElem?_eq_getElem (by rw [List.length_replicate];omega),
        List.getElem_replicate] at y
      contradiction
    rw [List.getElem?_append_right (by rw [List.length_replicate];omega),
      List.length_replicate] at y
    exact ⟨_,y,by unfold trial;omega⟩
  rintro ⟨i,g,rfl⟩
  unfold trial
  rw [List.getElem?_append_right (by rw [List.length_replicate];omega),
    List.length_replicate,show (2*(base d+i)+1)/2-base d=i by omega]
  exact ⟨by omega,g⟩

theorem command (h : w.length=2^d) (j : Nat) :
    target.marked (source d w j) ↔ j%6=5 ∧ line d w (2*(j/6)+1)=true := by
  rw [classified h,selected]
  unfold stepAt trial
  constructor
  · rintro ⟨i,g,rfl⟩
    exact ⟨by omega,i,g,by omega⟩
  rintro ⟨_,i,g,e⟩
  exact ⟨_,g,by omega⟩

theorem timing (d : Nat) (w : Tape) (i : Nat) :
    time d w (stepAt (base d+i))=report (line d w) (trial d i) := by
  unfold time clock report stepAt trial
  rw [show (6*(base d+i)+5)/6=base d+i by omega]
  omega

theorem observed (h : w.length=2^d) (t : Nat) :
    alarm.fires (run (start d w) t) ↔ ∃ j,target.marked (source d w j) ∧ t=time d w j := by
  rw [(active d w).exact]
  constructor
  · rintro ⟨k,y,e⟩
    obtain ⟨i,g,rfl⟩ := (selected _ _ _).mp y
    exact ⟨_,(classified h _).mpr ⟨i,g,rfl⟩,e.trans (timing ..).symm⟩
  rintro ⟨j,f,e⟩
  obtain ⟨i,g,rfl⟩ := (classified h j).mp f
  exact ⟨_,(selected _ _ _).mpr ⟨i,g,rfl⟩,e.trans (timing ..)⟩

theorem bounded (d : Nat) (w : Tape) (j : Nat) :
    clock j≤time d w j ∧ time d w j≤clock j+1 := by
  unfold time
  cases memory (line d w) (2*(j/6)+1) <;> simp

theorem forward (i j : Nat) (l : i<j) : clock i+3≤clock j := by unfold clock;omega

theorem between (h : w.length=2^d) (j : Nat) :
    (∃ t,clock j≤t ∧ t<clock (j+1) ∧ alarm.fires (run (start d w) t)) ↔
      target.marked (source d w j) := by
  constructor
  · rintro ⟨t,l,u,f⟩
    obtain ⟨k,g,rfl⟩ := (observed h _).mp f
    have a := bounded d w k
    rcases Nat.lt_trichotomy k j with y|y|y
    · have := forward k j y;omega
    · exact y ▸ g
    by_cases b : k=j+1
    · subst k;omega
    have := forward (j+1) k (by omega)
    omega
  intro g
  have a := bounded d w j
  have := forward j (j+1) (by omega)
  exact ⟨_,a.1,by omega,(observed h _).mpr ⟨_,g,rfl⟩⟩

end Rule30.Quick.Stop.Flags
