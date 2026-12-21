import Rule30.BobbinLogicReturnCyclerRelayHead

/-! A local observation made at every source command. No sweep
index, position modulo five, or register parsing occurs in Double. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice.Head
open HiddenTile.Ivy.Fifo (line Word)
open Reel (ticks)
set_option Elab.async false
set_option maxRecDepth 12500

def Double (w : Word) (t : Nat) := ∃x, line source w t=true::true::x
def Recurs (w : Word) := ∀N, ∃t, N≤t ∧ Double w t

def Isolated : Word → Prop
  | [] => True
  | b::t => (b=true → ∃z,t=false::z) ∧ Isolated t

theorem Isolated.join {x y : Word} (a : Isolated x) (b : Isolated y) :
    Isolated (x++y) := by
  induction x with
  | nil => exact b
  | cons d x ih =>
    rw [List.cons_append,Isolated]
    refine ⟨?_,ih a.2⟩
    intro t
    obtain ⟨z,rfl⟩ := a.1 t
    exact ⟨_,rfl⟩

theorem Isolated.suffix {x : Word} (a : Isolated x) (i : Nat) :
    Isolated (x.drop i) := by
  induction i generalizing x with
  | zero => exact a
  | succ i ih =>
    cases x with
    | nil => exact True.intro
    | cons b x => exact ih a.2

theorem bodyClean (m : Nat) {x d : Digit} (a : Isolated (birth x)) (b : Isolated (birth d)) :
    Isolated (body x m d) := by
  apply Isolated.join _ b
  induction m with
  | zero => exact True.intro
  | succ m ih =>
    change Isolated (children (x::ticks x m))
    rw [children,List.flatMap_cons]
    exact a.join ih

theorem clear {w : Word} {s t : Nat} (a : Isolated (line source w s))
    (l : s≤t) (u : t<s+(line source w s).length) : ¬Double w t := by
  let row := line source w s
  have e : t-s<row.length := by unfold row;omega
  have h := sweep (w:=w) (t:=s) (x:=row.take (t-s)) (y:=row.drop (t-s))
    (List.take_append_drop _ _).symm
  rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt e),Nat.add_sub_of_le l] at h
  have c : Isolated (row.drop (t-s)) := a.suffix _
  have q : 0<(row.drop (t-s)).length := by rw [List.length_drop];omega
  cases r : row.drop (t-s) with
  | nil => rw [r] at q;contradiction
  | cons b z =>
    rw [r] at c h
    cases b
    · simp [Double,h]
    obtain ⟨v,rfl⟩ := c.1 rfl
    simp [Double,h]

theorem interval (s : Nat → Nat) (up : ∀i, s i<s (i+1)) {t : Nat} (l : s 0≤t) :
    ∃i,s i≤t ∧ t<s (i+1) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  induction d with
  | zero => exact ⟨0,Nat.le_refl _,up 0⟩
  | succ d ih =>
    obtain ⟨i,a,b⟩ := ih (by omega)
    by_cases e : s 0+(d+1)<s (i+1)
    · exact ⟨i,by omega,e⟩
    exact ⟨i+1,by omega,by have := up (i+1);omega⟩

variable {k n : Nat}

theorem absent (h : Hits k n false) (m : Nat) :
    let w := seed k n m
    ∀t, stamp w (launch k+1)≤t → ¬Double w t := by
  let w := seed k n m
  let s (i : Nat) := stamp w (launch k+i+1)
  have a : Isolated (birth 1) := by simp [birth,Isolated,Y]
  have b : Isolated (birth 2) := by simp [birth,Isolated,X]
  have up (i : Nat) : s i<s (i+1) := by
    change s i<stamp w (launch k+i+1+1)
    rw [stamp]
    apply Nat.lt_add_of_pos_right
    rcases rowQuiet h m i with e|e <;> unfold w <;> rw [e,body,List.length_append]
    · change 0<_+5;omega
    · change 0<_+5;omega
  dsimp only
  intro t l
  obtain ⟨i,c,d⟩ := interval s up l
  apply clear (w:=w) (s:=s i) _ c
  · exact d
  unfold s w
  rcases rowQuiet h m i with e|e <;> rw [e]
  · exact bodyClean m a b
  · exact bodyClean m b a

theorem present (h : Hits k n true) (m : Nat) :
    Recurs (seed k n m) := by
  let w := seed k n m
  let s (j : Nat) := stamp w (launch k+(3*j+2)+1)
  have up (j : Nat) : j≤s j := by
    induction j with
    | zero => omega
    | succ j ih =>
      have g : 0<(line source w (s j)).length := by
        unfold s w
        rw [rowMoving h,body,List.length_append]
        change 0<_+5
        omega
      rw [show s (j+1)=stamp w (launch k+(3*j+2)+1+1+1+1) by unfold s;congr 1,
          stamp,stamp,stamp]
      unfold s at ih g
      omega
  intro N
  let x := children (ticks 1 (m+N))++[false,false]
  have e : line source w (s N)=x++[true,true,false] := by
    unfold s w x
    rw [rowMoving h,body,List.append_assoc]
    rfl
  exact ⟨s N+x.length,by have := up N;omega,_,sweep e⟩

theorem localTest {b : Bool} (h : Hits k n b) (m : Nat) :
    Recurs (seed k n m) ↔ b=true := by
  cases b
  · refine ⟨fun a => ?_,fun v => by contradiction⟩
    obtain ⟨t,u,v⟩ := a (stamp (seed k n m) (launch k+1))
    exact (absent h m t u v).elim
  · exact ⟨fun _ => rfl,fun _ => present h m⟩

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Relay.Choice.Head
