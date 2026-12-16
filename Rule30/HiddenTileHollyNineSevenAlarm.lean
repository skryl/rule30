import Rule30.HiddenTileHollyNineSeven

/-! The compact schedule uses exactly one probe per source step.
Both local words and the entire oscillator trace refer to emptiness
of the actual source tape. -/
namespace Rule30.HiddenTile.Holly.Home.Nine.Seven
open Ivy.Fifo (Word line)
open Atlas (Fits atStep)

variable {w z : Word} {x y : Row}

def alarm (w : Word) (t : Nat) := ∃n,t=36861*n+952 ∧ line source w n=[]
def loss (w : Word) (t : Nat) := ∃n,t=36861*n+1438 ∧ line source w n=[]

theorem probe (n : Nat) : feed (3*n)=opcode 5 := by
  rw [feed,show 3*n%3=0 by omega]
  simp

theorem tested (h : Fits books w) (k : Nat) :
    active (feed k) (state feed 0 (Atlas.label books w 0) k) ↔
      ∃n,k=3*n ∧ line source w n=[] := by
  by_cases g : k%3=0
  · let n := k/3
    have e : k=3*n := by unfold n;omega
    rw [e,computed h,probe,mark]
    have a : Atlas.label books w n=4 ↔ line source w n=[] := Atlas.Book.empty (h n)
    rw [a]
    constructor
    · exact fun q => ⟨n,rfl,q⟩
    rintro ⟨r,u,v⟩
    rwa [show n=r by omega]
  constructor
  · intro a
    have b := a.1
    have c := silent g
    omega
  rintro ⟨_,l,_⟩
  omega

theorem Loaded.read (g : Loaded x w) (h : Fits books w) (n : Nat) (i : Phase) :
    (shows (run x (36861*n)) i ↔ i=Atlas.label books w n) ∧
    (atStep books n).word (Atlas.label books w n)=line source w n := by
  have e := Aligned.stored g (3*n) i
  rw [computed h,show 12287*(3*n)=36861*n by omega] at e
  exact ⟨e,h n⟩

theorem Loaded.alarm (g : Loaded x w) (h : Fits books w) (t : Nat) :
    (found x t ↔ Seven.alarm w t) ∧ (detector.fires (run x t) ↔ Seven.alarm w t) := by
  unfold Loaded at g
  rw [g.decode,g.detect,and_self]
  constructor
  · rintro ⟨k,rfl,a⟩
    obtain ⟨n,rfl,b⟩ := (tested h _).mp a
    exact ⟨n,by unfold anchor period;omega,b⟩
  rintro ⟨n,rfl,b⟩
  exact ⟨3*n,by unfold anchor period;omega,(tested h _).mpr ⟨n,rfl,b⟩⟩

theorem Loaded.high (g : Loaded x w) (h : Fits books w) (n : Nat) :
    run x (36861*n+1438) sensor=false ↔ line source w n=[] := by
  rw [show 36861*n+1438=anchor (3*n)+486 by unfold anchor period;omega,
    Aligned.hears g _ _ (by decide),probe,computed h,heard]
  have e : Atlas.label books w n=4 ↔ line source w n=[] := Atlas.Book.empty (h n)
  rw [←e]
  split
  · rename_i b
    exact iff_of_true rfl ((mark _).mp b.1)
  rename_i b
  exact iff_of_false (by decide) (fun a => b ⟨(mark _).mpr a,rfl⟩)

theorem Loaded.trace (g : Loaded x w) (h : Fits books w) (p : Loaded y z) (q : Fits books z)
    (t : Nat) (u : ∀n,t=36861*n+1438 → (line source w n=[] ↔ line source z n=[])) :
    run x t sensor=run y t sensor := by
  apply Aligned.trace g p
  intro k l
  rw [tested h,tested q]
  constructor
  · rintro ⟨n,rfl,b⟩
    exact ⟨n,rfl,(u n (by unfold period at l;omega)).mp b⟩
  rintro ⟨n,rfl,b⟩
  exact ⟨n,rfl,(u n (by unfold period at l;omega)).mpr b⟩

theorem Loaded.difference (g : Loaded x w) (h : Fits books w) (p : Loaded y z)
    (q : Fits books z) (v : ∀n,line source z n≠[]) (t : Nat) :
    run x t sensor≠run y t sensor ↔ loss w t := by
  constructor
  · intro d
    apply Classical.byContradiction
    intro a
    apply d
    apply g.trace h p q
    intro n e
    exact iff_of_false (fun b => a ⟨n,e,b⟩) (v n)
  rintro ⟨n,rfl,b⟩
  rw [(g.high h n).mpr b]
  exact fun e => v n ((p.high q n).mp e.symm)

end Rule30.HiddenTile.Holly.Home.Nine.Seven
