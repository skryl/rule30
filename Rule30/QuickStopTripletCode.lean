import Rule30.QuickStopTripletInput

/-! A single fifty-five-cell installation and a fixed detector for every tape of length at most three. -/
namespace Rule30.Quick.Stop.Free.Port.Triplet

def sim : Simulation (@CTS.next program) CTS.halted Signal.now.alarm where
  Rel := Rel
  finish := by
    intro c x h d
    have e : ended c 0 := ⟨fun _ l => by omega,d⟩
    exact ⟨21,(h.wait.1.spot .now 21).mpr ⟨1,h.finish e,rfl⟩⟩
  advance := by
    intro c x h d
    refine ⟨11,by decide,h.step d,?_⟩
    intro t l g
    obtain ⟨j,e,u⟩ := (h.wait.1.spot .now t).mp g
    change t=11*j+10 at u
    rw [show j=0 by omega] at e
    exact Bool.false_ne_true (h.wait.2.symm.trans e.1)

def encoding : Encoding where
  left := code.left
  right := code.right
  start _ := -4
  data w := List.ofFn fun i : Fin 55 => row w (-4+↑i.val)

theorem small (w : List Bool) : input w<2^50 := by
  match w with
  | [] => decide +kernel
  | [v] => cases v <;> decide
  | [a,b] => cases a <;> cases b <;> decide
  | a::b::c::_ =>
    cases b <;> simp only [input] <;> cases a <;> cases c <;> decide

theorem encoded (w : List Bool) : encoding.row w=row w := by
  funext i
  rw [Encoding.row]
  by_cases lo : i< -4
  · rw [if_pos (show i<encoding.start w from lo)]
    let j := (-4-i-1).toNat
    have h : encoding.left.read (encoding.start w-i-1).toNat=background j := by
      simp only [encoding,code,Period.read,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn]
      exact read_mod j
    rw [h,show i= -↑(j+5:Nat) by unfold j;omega,row,seedRow,Decade.west]
    rfl
  rw [if_neg (show ¬i<encoding.start w from lo)]
  have l : (encoding.data w).length=55 := by simp only [encoding,List.length_ofFn]
  have s : encoding.start w= -4 := rfl
  dsimp only
  split
  · simp only [encoding,List.get_eq_getElem,List.getElem_ofFn]
    rw [show -4+↑(i-(-4)).toNat=i by omega]
  next h =>
    rw [l,s] at h
    obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
    rw [row,seedRow,Decade.east,Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le (small w) (Nat.pow_le_pow_right (by decide) (by omega)))]
    exact (show ∀ j, (⟨[false],by decide⟩ : Period).read j=false by intro k;simp [Period.read]) _

variable {w : List Bool}

theorem load (a : w.length≤3) : Rel (CTS.initial program w) (encoding.row w) := by
  rw [encoded]
  exact start a

theorem exact (a : w.length≤3) :
    Halts CTS.next CTS.halted (CTS.initial program w) ↔
      Signal.now.alarm.eventually (encoding.row w) ∧ ∃ t,reports (encoding.row w) t := by
  have f := (load a).report
  have g := sim.correct (load a)
  exact ⟨fun h => ⟨g.mp h,f.mpr h⟩,fun h => f.mp h.2⟩

end Rule30.Quick.Stop.Free.Port.Triplet
