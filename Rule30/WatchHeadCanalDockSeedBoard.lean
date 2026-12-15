import Rule30.WatchHeadCanalDockSeed

/-! All installations are translates of ordinary launch phases of
one fixed initial row. The displacement is a weighted sum of raw
input bits. No pin edits are used, even for a generated symbol. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Seed
open Compass.Pulse (Word)
open Fast (Top)
open Ruler (frame)
open Watched.Control.Motion.Vault (Ray.walk)

def age (w : Word) := 2*launch 0 w
def displacement (w : Word) : Int :=
  16*↑(body w.tail)+12*↑(2^(3*w.length):Nat)*↑(w.head?.getD false).toNat-64

def slide (x : Row) (r : Int) (i : Int) := x (i+r)
def board (w : Word) := slide (run initial (age w)) (displacement w)
def startAt (w : Word) : Int := bottom deck 80-41*↑(12*age w:Nat)-displacement w
def pivot (w : Word) : Int := -80+↑(age w)-displacement w
def code : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start w := startAt w+1
  data w := List.ofFn fun i : Fin (pivot w+10-startAt w).toNat => board w (startAt w+1+↑i.val)

theorem shifted (x : Row) (r : Int) (t : Nat) : run (slide x r) t=slide (run x t) r := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,ih,run]
    funext i
    rw [Rule30.step,slide,slide,slide,slide,Rule30.step,
      show i-1+r=i+r-1 by omega,show i+1+r=i+r+1 by omega]

theorem forward (w : Word) (t : Nat) :
    run (board w) t=slide (run initial (age w+t)) (displacement w) := by
  rw [board,shifted,run_add]

private theorem back (s : Deck) : Lower (s.base 80) (bottom s 80) 0 :=
  (show Frame s 80 from ⟨s.base 80,by decide,fun _ _ => rfl,fun _ _ => rfl⟩).lower

theorem lower : Lower initial (bottom deck 80) 0 := back deck

private theorem groundShift (t i j : Nat) : ground t (41*j+i)=ground (t+j) i := by
  induction j generalizing t with
  | zero => simp
  | succ j ih =>
    rw [show 41*(j+1)+i=41*j+i+41 by omega,ground,skew]
    exact (ih (t+1)).trans (by rw [show t+1+j=t+(j+1) by omega])

theorem left (w : Word) : Lower (board w) (startAt w) 0 := by
  intro i
  rw [board,slide,startAt,show bottom deck 80-41*↑(12*age w:Nat)-displacement w-↑i+
    displacement w=bottom deck 80-↑(41*(12*age w)+i:Nat) by omega,
    lower.unreached _ _ (by omega),groundShift]
  simp only [ground,field,show (age w+12*age w)%13=0%13 by omega]

theorem exposed (w : Word) : Top (board w) (pivot w) (Ray.walk 1489 (age w)) := by
  intro i
  rw [board,slide,pivot,←high.run (age w) i,frame]
  congr 1
  omega

theorem header (w : Word) : Top (board w) (pivot w+7) 11 := by
  have h : Top initial (-80+↑(7:Nat)) 11 := high.higher 7
  have p := h.run (age w)
  rw [Edge.cycling,Edge.crown,if_pos (by unfold age;omega)] at p
  intro i
  rw [board,slide,pivot,←p i,frame]
  congr 1
  omega

theorem short (w : Word) (i : Int) (l : pivot w+10<i) : board w i=false := by
  obtain ⟨j,rfl⟩ : ∃ j : Nat, i=pivot w+7+↑j := ⟨(i-(pivot w+7)).toNat,by omega⟩
  rw [header]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 11<2^4)
    (Nat.pow_le_pow_right (by decide) (by omega)))

theorem placed (w : Word) : code.row w=board w := by
  funext i
  rw [Encoding.row]
  dsimp only [code]
  by_cases h : i≤startAt w
  · rw [if_pos (by omega),wall_read]
    have p := left w (startAt w+1-i-1).toNat
    rw [show startAt w-↑(startAt w+1-i-1).toNat=i by omega] at p
    exact p.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,
      show startAt w+1+↑(i-(startAt w+1)).toNat=i by omega]
  rename_i a
  simp only [List.length_ofFn] at a
  rw [short w i (by omega)]
  exact (show ∀ k : Nat, (⟨[false],by decide⟩:Period).read k=false by intro k;simp [Period.read]) _

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Dock.Seed
