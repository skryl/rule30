import Rule30.TrackFlagSoloSchedule

/-! The first four departure pauses are mandatory. The fifth
transmits a raw bit. The remaining pauses have no data role. -/
namespace Rule30.TrackPairRead.Solo
open Rotor.Front.Pair.Compass
open Ruler (frame)
open Pulse (Word)
open Queue (panel)
open TrackFlag.Walk (epoch edge within reaches growth cover)
open TrackFlag.Walk.Feed (date valid wins snapshot winning)
open Single (Begins)
set_option Elab.async false
set_option maxHeartbeats 2400000

def advance (b : Bool) (n : Nat) := if b=false ∧ 5≤n then n-1 else n
def allow (p : CTS.Program) (e : Nat) := !decide (valid p e) || TrackFlag.Slate.signal e

theorem opening (b : Bool) {n : Nat} (l : n<5) : advance b n=n := by
  rw [advance,if_neg (by omega)]

theorem gradual (b : Bool) (n : Nat) :
    advance b n≤advance b (n+1) ∧ advance b (n+1)≤advance b n+1 := by
  cases b <;> simp only [advance,Bool.true_eq_false,false_and,true_and,if_false]
  · repeat' split
    all_goals omega
  omega

def amount (p : CTS.Program) (e t : Nat) :=
  depth e+min (jump e)
    ((if valid p e ∧ date p e-3≤t then 1 else 0)+advance (allow p e) (t-(finish p e+1)))
def level (p : CTS.Program) (t : Nat) := amount p (epoch p t) t
def path (p : CTS.Program) (t : Nat) : Int := ↑t-2-↑(level p t)
def view (p : CTS.Program) (x : Row) (t : Nat) := run x t (path p t)
def holds (p : CTS.Program) (t : Nat) := path p t=path p (t-1)

variable {p : CTS.Program} {e t : Nat}

theorem early (h : t<date p e-3) : amount p e t=depth e := by
  have f : date p e≤finish p e := Nat.le_add_right ..
  rw [amount,if_neg (fun v => Nat.not_le_of_lt h v.2),show t-(finish p e+1)=0 by omega]
  simp [advance]

theorem late (h : finish p e+21≤t) : amount p e t=depth (e+1) := by
  have f := distance e
  rw [amount,←f.2.2]
  have d : date p e≤finish p e := Nat.le_add_right ..
  by_cases g : valid p e
  · rw [if_pos ⟨g,by omega⟩]
    unfold advance
    split <;> omega
  simp only [allow,g,decide_false,Bool.not_false,Bool.true_or,advance,
    Bool.true_eq_false,false_and,if_false]
  omega

theorem straddle (p : CTS.Program) (t : Nat) :
    level p t=amount p (epoch p (t+1)) t := by
  let e := epoch p t
  let d := epoch p (t+1)
  have a := (within p e t).mp rfl
  have u : e≤d := by
    by_cases y : d<e
    · have b := (reaches p d t).mpr y
      have c := (within p d (t+1)).mp rfl
      omega
    omega
  by_cases h : d=e
  · exact congrArg (fun k => amount p k t) h.symm
  have g := (reaches p e (t+1)).mpr (show e<d by omega)
  have q : t+1=edge p (e+1) := by omega
  have m : d=e+1 := (within p _ _).mpr ⟨.inr (by omega),by
    have f := growth p (e+1)
    omega⟩
  change amount p e t=amount p d t
  rw [m]
  have y := room p e
  have z := room p (e+1)
  rw [late (by omega),early (by omega)]

theorem speed (p : CTS.Program) (t : Nat) :
    path p (t+1)=path p t ∨ path p (t+1)=path p t+1 := by
  let e := epoch p (t+1)
  have y : date p e≤finish p e := Nat.le_add_right ..
  rw [path,path,straddle p t,level]
  have h : ∀i,i≤finish p e+1 → advance (allow p e) (i-(finish p e+1))=0 := by
    intro i l
    rw [Nat.sub_eq_zero_of_le l,opening _ (by decide)]
  change ((t+1:Nat):Int)-2-↑(amount p e (t+1))=(t:Int)-2-↑(amount p e t) ∨
    ((t+1:Nat):Int)-2-↑(amount p e (t+1))=(t:Int)-2-↑(amount p e t)+1
  unfold amount
  by_cases k : t<finish p e+1
  · rw [h _ k,h _ (by omega)]
    by_cases u : valid p e
    · simp only [u,true_and]
      repeat' split
      all_goals omega
    simp only [u,false_and,if_false]
    omega
  have u := gradual (allow p e) (t-(finish p e+1))
  rw [show t+1-(finish p e+1)=t-(finish p e+1)+1 by omega]
  simp only [show date p e-3≤t by omega, show date p e-3≤t+1 by omega, and_true]
  omega

theorem paused (g : 0<t) (v : holds p t) (u : epoch p t=e) :
    (valid p e ∧ t=date p e-3) ∨ finish p e+2≤t ∧ t≤finish p e+21 := by
  have y := straddle p (t-1)
  rw [Nat.sub_add_cancel g,u] at y
  have a : level p t=amount p e t := by rw [level,u]
  rw [holds,path,path,y,a] at v
  by_cases b : finish p e+21<t
  · rw [late (by omega),late (by omega)] at v;omega
  by_cases k : finish p e+2≤t
  · exact .inr ⟨k,by omega⟩
  unfold amount at v
  rw [opening _ (by omega : t-1-(finish p e+1)<5),
    opening _ (by omega : t-(finish p e+1)<5)] at v
  by_cases r : valid p e
  · simp only [r,true_and] at v
    repeat' split at v
    all_goals exact .inl ⟨r,by omega⟩
  simp only [r,false_and,if_false] at v
  omega

theorem during (a : date p e≤t+8) (b : t≤finish p e+30) : epoch p t=e := by
  have := room p e
  exact (within ..).mpr ⟨.inr (by omega),by omega⟩

theorem before (e : Nat) (p : CTS.Program) :
    path p (date p e-4)=ray e+↑(date p e-4:Nat) := by
  have := room p e
  rw [path,level,during (e:=e) (by omega) (by unfold finish;omega),early (by omega)]
  unfold ray
  omega

theorem through (g : valid p e) (l : date p e-3≤t) (b : t≤finish p e+1) :
    path p t=ray e-1+↑t := by
  have f := distance e
  rw [path,level,during (e:=e) (by omega) (by omega),amount,if_pos ⟨g,l⟩,opening _ (by omega)]
  unfold ray
  omega

theorem after (g : valid p e) (j : Nat) (l : j≤4) :
    path p (finish p e+1+j)=ray e-1-↑j+↑(finish p e+1+j) := by
  have f := distance e
  have y : date p e≤finish p e := Nat.le_add_right ..
  rw [path,level,during (e:=e) (by omega) (by omega),amount,if_pos ⟨g,by omega⟩,opening _ (by omega)]
  unfold ray
  omega

theorem sixth (g : valid p e) :
    path p (finish p e+6)=ray e-(if TrackFlag.Slate.signal e then 6 else 5)+↑(finish p e+6:Nat) := by
  have f := distance e
  have y : date p e≤finish p e := Nat.le_add_right ..
  rw [path,level,during (e:=e) (by omega) (by omega),amount,if_pos ⟨g,by omega⟩]
  rw [show finish p e+6-(finish p e+1)=5 by omega]
  cases z : TrackFlag.Slate.signal e <;> simp [ray,advance,allow,g,z] <;> omega

theorem coast (a : finish p e+21≤t) (b : t<edge p (e+1)) :
    path p t=ray (e+1)+↑t := by
  have h := room p e
  have y : date p e≤finish p e := Nat.le_add_right ..
  rw [path,level,(within ..).mpr ⟨.inr (by omega : edge p e≤t),b⟩,late a]
  unfold ray
  omega

end Rule30.TrackPairRead.Solo
