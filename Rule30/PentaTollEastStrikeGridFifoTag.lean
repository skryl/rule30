import Rule30.PentaTollEastStrikeGridFifoDetector

/-! An ordinary two-rule cyclic tag program on a restricted, unbounded
family of input words. The front and the full list operation agree
at every command, including the indefinitely repeated pair. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Tag
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 650

def program : CTS.Program := ⟨2,by decide,fun i => if i.val=0 then [true,true] else []⟩
def config (k : Nat) (w : List Bool) : CTS.Config program :=
  ⟨⟨k%2,Nat.mod_lt _ (by decide : 0<2)⟩,w⟩

/-- The first one, if any, must be in an even slot. Further
original ones must occupy odd slots. The original length is odd
so a generated pair starts in the phase with empty production. -/
def Aligned (p : List Bool) := p.length%2=1 ∧
  ∀k,∀h : k<p.length,p[k]=true → (k%2=0 ↔ Append.seen p k=false)

theorem tick (k : Nat) (a : Bool) (w : List Bool) :
    CTS.next (config k (a::w))=
      config (k+1) (w ++ if a && decide (k%2=0) then [true,true] else []) := by
  have f : (⟨(k%2+1)%2,Nat.mod_lt _ (by decide : 0<2)⟩ : Fin 2)=
      ⟨(k+1)%2,Nat.mod_lt _ (by decide)⟩ := by
    apply Fin.ext
    dsimp
    omega
  cases a <;> simp [config,CTS.next,program,f]

variable {p : List Bool} {k : Nat}

theorem preliminary (a : Aligned p) (l : k<p.length) :
    CTS.next (config k (Append.queue p k))=config (k+1) (Append.queue p (k+1)) := by
  rw [Append.before l,tick,Append.carrying (by omega),Append.update l]
  cases h : p[k]
  · simp
  have b := a.2 k l h
  cases q : Append.seen p k
  · have z := b.mpr q
    simp [z,Append.full]
  have z : ¬k%2=0 := fun e => Bool.false_ne_true ((b.mp e).symm.trans q)
  simp [z,Append.full]

theorem tail (a : Aligned p) (l : p.length≤k) (g : Append.queue p k≠[]) :
    CTS.next (config k (Append.queue p k))=config (k+1) (Append.queue p (k+1)) := by
  have z : p.any id=true := by
    cases h : p.any id
    · exact False.elim (g ((Append.empty _ _).mp (decide_eq_true ⟨h,l⟩)))
    rfl
  have r := a.1
  let n := (k-p.length)/2
  have c := Append.feedback z n
  by_cases d : (k-p.length)%2=0
  · have e : k=p.length+2*n := by unfold n;omega
    rw [e,c.1,c.2,tick]
    simp [r]
  have e : k=p.length+2*n+1 := by unfold n;omega
  rw [e,c.2,show p.length+2*n+1+1=p.length+2*(n+1) by omega,
    (Append.feedback z (n+1)).1,tick]
  simp [show (p.length+2*n+1)%2=0 by omega,show p.length+2*n+1+1=p.length+2*(n+1) by omega]

theorem step (a : Aligned p) (g : Append.queue p k≠[]) :
    CTS.next (config k (Append.queue p k))=config (k+1) (Append.queue p (k+1)) := by
  by_cases l : k<p.length
  · exact preliminary a l
  exact tail a (by omega) g

def simulation : Simulation (@CTS.next program) (@CTS.halted program) Plate.alarm where
  Rel c x := ∃p u k,Aligned p ∧ c=config k (Append.queue p k) ∧ x=Plate.atSlot p u k
  finish := by
    rintro _ _ ⟨p,u,k,_,rfl,rfl⟩ h
    exact ⟨69537,Plate.finish p u k h⟩
  advance := by
    rintro _ _ ⟨p,u,k,a,rfl,rfl⟩ h
    exact ⟨524288,by decide,⟨p,u,k+1,a,step a h,Plate.nextSlot p u k⟩,Plate.safe p u k h⟩

theorem init (a : Aligned p) (u : List Bool) :
    simulation.Rel (CTS.initial program p) ((Append.install p).row u) := by
  refine ⟨p,u,0,a,?_,rfl⟩
  rw [(Prod.mk.inj (Append.initial p)).2]
  rfl

theorem correct (a : Aligned p) (u : List Bool) :
    Halts CTS.next CTS.halted (CTS.initial program p) ↔
      Plate.alarm.eventually ((Append.install p).row u) :=
  simulation.correct (init a u)

theorem zeros (b : Bool) (m : Nat) : Aligned (b::List.replicate (2*m) false) := by
  constructor
  · rw [List.length_cons,List.length_replicate]
    omega
  intro j l z
  cases j with
  | zero => simp [Append.seen]
  | succ j => simp at z

theorem control (b : Bool) (m : Nat) (u : List Bool) :
    Halts CTS.next CTS.halted (CTS.initial program (b::List.replicate (2*m) false)) ↔
      Plate.alarm.eventually ((Append.family (List.replicate (2*m) false)).row (b::u)) := by
  rw [Append.realized]
  exact correct (zeros b m) u

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Tag
