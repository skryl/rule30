import Rule30.CompassBellApertureSevenSoundPulse

/-!
A period-thirteen oscillator whose entire face lies on and west
of site zero. A packet breaks the return by inverting its last
cell. No time comparison is needed to read the four-cell alarm.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound
open Rotor.Front.Pair.Compass.Queue.Tower (trial)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal (Lower)

def face (x : Row) := (x (-3),x (-2),x (-1),x 0)
def beat (t : Nat) :=
  (Canal.ground t 3,Canal.ground t 2,Canal.ground t 1,Canal.ground t 0)
def alarmBit : Detector := ⟨-3,[false,false,true,false],by decide⟩

theorem alarmBit_iff (x : Row) :
    alarmBit.fires x ↔ face x=(false,false,true,false) := by
  simp only [face,Prod.mk.injEq]
  constructor
  · intro h
    exact ⟨h ⟨0,by decide⟩,h ⟨1,by decide⟩,h ⟨2,by decide⟩,h ⟨3,by decide⟩⟩
  rintro ⟨a,b,c,d⟩ ⟨i,l⟩
  change i<4 at l
  match i with
  | 0 => exact a
  | 1 => exact b
  | 2 => exact c
  | 3 => exact d
  | _+4 => omega

theorem period (t : Nat) : beat (t+13)=beat t := by
  simp only [beat,Canal.ground,Canal.field,show (t+13)%13=t%13 by omega]

private theorem least : ∀ n : Fin 13,n.val≠0 →
    ¬∀ j : Fin 13,Canal.clock j.val=Canal.clock (j.val+n.val) := by decide +kernel

theorem fundamental (n : Nat) (l : 0<n) (u : n<13) :
    ∃ j<13,Canal.clock j≠Canal.clock (j+n) := by
  apply Classical.byContradiction;intro a
  apply least ⟨n,u⟩ (Nat.ne_of_gt l)
  intro j;apply Classical.byContradiction;intro g
  exact a ⟨j.val,j.isLt,g⟩

theorem ordinary (t : Nat) : beat t≠(false,false,true,false) := by
  have h : ∀ i : Fin 13,beat i.val≠(false,false,true,false) := by decide +kernel
  have g := h ⟨t%13,by omega⟩
  simp only [beat,Canal.ground,Canal.field,Nat.mod_mod] at g
  exact g

variable {s : Row} {t : Nat}

theorem normal (p : Lower s 0 t) : face s=beat t :=
  Prod.ext (p 3) (Prod.ext (p 2) (Prod.ext (p 1) (p 0)))

theorem silent (p : Lower s 0 t) : ¬alarmBit.fires s := by
  rw [alarmBit_iff,normal p]
  exact ordinary t

theorem inverted (p : Lower s 0 t) (h : alarm.fires s) :
    step s 0=(!Canal.clock (t+1)) ∧
      ∀ i : Nat,step s (0-↑(i+1:Nat))=Canal.ground (t+1) (i+1) := by
  let y := trial s 1 false
  have a : Lower y 0 t := by
    intro i;rw [show y=trial s 1 false by rfl,trial,if_neg (by omega),p]
  have b : Lower (step y) 0 (t+1) := a.next (by simp [Canal.hit,y,trial])
  obtain ⟨u,v⟩ := (alarm_iff _).mp h
  constructor
  · rw [←b.current,step,step,show y=trial s 1 false by rfl,
      show (0:Int)-1= -1 by rfl,show (0:Int)+1=1 by rfl]
    simp [trial,u,v,localRule]
  intro i
  rw [←b (i+1),step,step]
  simp only [y,trial,if_neg (by omega : (0:Int)-↑(i+1:Nat)-1≠1),
    if_neg (by omega : (0:Int)-↑(i+1:Nat)≠1),if_neg (by omega : (0:Int)-↑(i+1:Nat)+1≠1)]

theorem disturbed (p : Lower s 0 t) (h : alarm.fires s) (v : t%13=11) :
    face (step s)=(false,false,true,false) := by
  obtain ⟨a,b⟩ := inverted p h
  have e : (t+1)%13=12 := by omega
  rw [face,show (-3:Int)=0-↑(2+1:Nat) by rfl,show (-2:Int)=0-↑(1+1:Nat) by rfl,
    show (-1:Int)=0-↑(0+1:Nat) by rfl,b,b,b,a]
  simp only [Canal.clock,Canal.ground,Canal.field,e]
  rfl

end Rule30.Watched.Control.Seven.Edge.Sound
