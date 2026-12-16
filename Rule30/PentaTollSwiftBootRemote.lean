import Rule30.PentaTollSwiftBootRaw

/-! Two independent pickup times on one fixed receiver. The first
actual bit controls both a western lamp and the internal phase.
The second is read from the east after that action. The answer
is reported once, with every other tick ruled out. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Remote
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

def cards : Program := fun j =>
  if j=3 then ⟨.oneLow,true,true⟩
  else if j=6 then ⟨.stop,false,true⟩
  else ⟨.stop,false,false⟩

def menu : Menu := fun g => if g=0 then some false else none
def tape := code cards menu 7 3
def rig := Eye.appendInput tape Preload.zeros
def first (x : Row) := sample x 1
def second (x : Row) := sample x 2

theorem fixed : Fixed cards menu 7 3 := by
  refine ⟨by decide,sameSupply (by decide) ?_ ?_⟩
  · intro i
    simp only [cards,if_neg (by omega : ¬7+3+i=3),if_neg (by omega : ¬7+3+i=6),
      if_neg (by omega : ¬7+i=3),if_neg (by omega : ¬7+i=6)]
  intro i
  rw [menu,menu,if_neg (by omega),if_neg (by omega)]

theorem edge : tape.start []+↑(tape.data []).length=8 := by
  simp only [tape,code,Diagonal.Packets.Spatial.encode,List.length_ofFn]
  omega

theorem installed (w : List Bool) : Fits (rig.row w) cards menu := by
  have g (i : Int) (a : i<8) : rig.row w i=row cards menu i :=
    (Eye.appendInput_left tape _ _ i (by rw [edge];exact a)).trans (congrFun fixed.built i)
  constructor
  · intro i l
    rw [g _ (by omega)]
    exact (seed cards menu).base i l
  intro i l
  rw [g _ (by omega)]
  exact (show Ready (row cards menu) cards menu 0 (false,false) from seed cards menu).data i l

private theorem pairVals (u : Nat → Bool) :
    (menu 1).getD (u 1)=u 1 ∧ (menu 2).getD (u 2)=u 2 := ⟨rfl,rfl⟩

theorem held {x : Row} (e : Fits x cards menu) (r : Nat) (l : r<3) :
    run x (length*(3+r)) 4=first x ∧ run x (length*(6+r)) 4=second x := by
  rw [e.data,e.data,show (3+r)/3=1 by omega,show (6+r)/3=2 by omega]
  rw [first,second]
  exact pairVals (sample x)

theorem visits (x : Row) : wire menu x 3=first x ∧ wire menu x 6=second x := by
  rw [wire,wire,current,current,show (3:Nat)/3=1 by decide,show (6:Nat)/3=2 by decide]
  rw [first,second]
  exact pairVals (sample x)

theorem physical (x : Row) : first x=run x 416878 220 ∧ second x=run x 834100 220 := by
  have t (i : Nat) (l : 0<i) : sample x i=run x (417222*i-344) 220 :=
    if_neg (Nat.ne_of_gt l)
  have a := t 1 (by decide)
  have b := t 2 (by decide)
  rw [show 417222*1-344=416878 by decide] at a
  rw [show 417222*2-344=834100 by decide] at b
  exact ⟨a,b⟩

theorem phase (v : Nat → Bool) :
    carry (control cards) v 3=false ∧ carry (control cards) v 6=v 3 := by
  simp [carry,control,cards,Rule.next]

theorem sent {x : Row} (e : Fits x cards menu) : run x 486767 (-1)=first x := by
  have b := (e.effect 3).output
  rw [pair,(phase _).1,(visits x).1] at b
  have h : (cards 3).act.bits ((cards 3).admit (false,first x))=[false,false,first x] := by
    cases first x <;> rfl
  rw [h] at b
  simp only [lights,←run_add,List.cons.injEq,and_true] at b
  exact b.2.2

theorem tagged (x : Row) (j : Nat) :
    mark x cards menu j=true ↔ j=6 ∧ first x=false ∧ second x=true := by
  by_cases h : j=6
  · subst j
    have a : receive cards menu x 3=first x := by
      rw [receive,(visits x).1,show (cards 3).active=true by rfl,Bool.true_and]
    rw [mark,Card.hit,pair,(phase _).2,a,(visits x).2]
    cases first x <;> cases second x <;> decide
  by_cases l : j=3
  · subst j
    simp [mark,Card.hit,cards]
  simp [mark,Card.hit,cards,h,l,Card.admit]

theorem alarm {x : Row} (e : Fits x cards menu) (t : Nat) :
    sparse (run x) t ↔ t=845679 ∧ first x=false ∧ second x=true := by
  rw [(e.every t).1,e.fires]
  constructor
  · rintro ⟨j,rfl,h⟩
    obtain ⟨rfl,a⟩ := (tagged x j).mp h
    exact ⟨rfl,a⟩
  rintro ⟨rfl,a⟩
  exact ⟨6,rfl,(tagged x _).mpr ⟨rfl,a⟩⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Remote
