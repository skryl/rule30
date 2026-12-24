import Rule30.BobbinLogicTailPrimeEpochSwitchStripTrainRearmCycle

/-! Place the recurring packet at the eastern end of the growing
storage of a migrating register. At each return the resulting word
splits again into the same western register, a longer middle word,
and the updated eastern packet. -/
namespace Rule30.WriteChain.Strip.Head.Train.Rearm

def start (e d : Bool) (v : Word) (p : Panel) :=
  system e d (v++p.word)

def width (v : Word) (m : Nat) := v.length+384*m

def middle (e d : Bool) (v : Word) (p : Panel) (m : Nat) :=
  (store e d (v++p.word) (32*m)).take (width v m)

theorem suffix (e d : Bool) (v : Word) (p : Panel) :
    channel (start e d v p) (11+↑v.length) p.word := by
  intro j
  have h := physicalStore e d (v++p.word) 0 (v.length+j)
  rw [store,placeAt,show (-(4*↑(0:Nat)):Int)+11+↑(v.length+j:Nat)=11+↑v.length+↑j
      by omega,←bit_drop,List.drop_left] at h
  exact h

theorem east (e d : Bool) (v : Word) (p : Panel) (m : Nat) :
    channel (Rule30.run (start e d v p) (256*m)) (11+↑v.length+256*↑m)
      (p.series m).word := cycle (suffix e d v p) m

theorem west (e d : Bool) (v : Word) (p : Panel) (m j : Nat) :
    Rule30.run (start e d v p) (256*m) (-(128*↑m)+↑j)=
      atBit (register e d++store e d (v++p.word) (32*m)) j := by
  have h := state e d (v++p.word) (32*m) j
  have a : result e d (32*m)=d := by
    rw [parity,show 32*m%2=0 by omega];cases e <;> cases d <;> rfl
  rw [show 8*(32*m)=256*m by omega,show placeAt (32*m)= -(128*↑m) by unfold placeAt;omega,
    a] at h
  exact h

private theorem equalBits {x y : Word} (l : x.length=y.length)
    (h : ∀j,atBit x j=atBit y j) : x=y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons a x ih =>
    cases y with
    | nil => simp at l
    | cons b y =>
      have r : a=b := h 0
      rw [r,ih (by simpa using l) (fun j => h (j+1))]

theorem total (e d : Bool) (v : Word) (p : Panel) (m : Nat) :
    (store e d (v++p.word) (32*m)).length=width v m+19 := by
  rw [space,List.length_append,Panel.length,width]
  omega

theorem length (e d : Bool) (v : Word) (p : Panel) (m : Nat) :
    (middle e d v p m).length=v.length+384*m := by
  rw [middle,List.length_take,total,Nat.min_eq_left (by omega)]
  rfl

theorem packet (e d : Bool) (v : Word) (p : Panel) (m : Nat) :
    (store e d (v++p.word) (32*m)).drop (width v m)=(p.series m).word := by
  apply equalBits
  · rw [List.length_drop,total,Panel.length];omega
  intro j
  have h := physicalStore e d (v++p.word) (32*m) (width v m+j)
  rw [show 8*(32*m)=256*m by omega,
      show placeAt (32*m)+11+↑(width v m+j:Nat)=11+↑v.length+256*↑m+↑j
        by unfold placeAt width;omega] at h
  rw [bit_drop,←h]
  exact east e d v p m j

theorem assembled (e d : Bool) (v : Word) (p : Panel) (m : Nat) :
    store e d (v++p.word) (32*m)=middle e d v p m++(p.series m).word := by
  rw [middle,←packet e d v p m,List.take_append_drop]

theorem retained (e d : Bool) (v w : Word) (p : Panel) (m : Nat)
    (h : middle e d v p m=middle e d w p m) : v=w := by
  have a : store e d (v++p.word) (32*m)=store e d (w++p.word) (32*m) := by
    rw [assembled,assembled,h]
  simpa using retains e d _ _ _ a

theorem together (e d : Bool) (v : Word) (p : Panel) (m : Nat) :
    channel (Rule30.run (start e d v p) (256*m)) (-(128*↑m))
      (register e d++(middle e d v p m++(p.series m).word)) := by
  intro j
  rw [west,assembled]

end Rule30.WriteChain.Strip.Head.Train.Rearm
