import Rule30.TrackSpoolClearOrbit
import Rule30.TrackSpoolSecondHalt

/-!
A fixed three-site detector on the unmodified period-five line. No
part of the mounting geometry depends on the data of a given length.
The physical test is a nonzero cold count, for arbitrary words. The
source equivalence below only covers the stated two-defect language.
-/
namespace Rule30.TrackSpool.Clear
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2400000

def detector : Detector := ⟨-2,[false,false,false],by decide⟩
def breaks (x : Row) := ∃ t,run x (t+5) 0≠run x t 0
def origin (m d l : Nat) : Int := 1+↑(20*m*l:Nat)-↑(instant d)
def mount (m d : Nat) (bs : Word) := board (origin m d bs.length) m bs

theorem cells (x : Row) : detector.fires x ↔ Pulse.hit x := by
  constructor
  · intro h
    exact ⟨h ⟨0,by decide⟩,h ⟨1,by decide⟩,h ⟨2,by decide⟩⟩
  rintro ⟨a,b,c⟩ ⟨_|_|_|j,h⟩
  · exact a
  · exact b
  · exact c
  change j.succ.succ.succ<3 at h
  omega

theorem alignment (m d l : Nat) : origin m d l%5=1 := by
  have := later d
  unfold origin
  rw [Nat.mul_assoc]
  omega

theorem carrier (m d l t : Nat) :
    run (Pulse.base (origin m d l)) t 0=decide (((1:Int)+3*t)%5<3) := by
  rw [Pulse.travel,Pulse.base]
  rw [Int.sub_zero,Int.add_emod,alignment,Int.add_emod (1:Int) (3*↑t)]
  rfl


variable {m d : Nat} {bs : Word}

theorem before (t : Nat) (h : t+span m bs+4≤instant d) :
    ¬detector.fires (run (mount m d bs) t) ∧
    run (mount m d bs) t 0=decide (((1:Int)+3*t)%5<3) := by
  have g (i : Int) (a : -2≤i) :
      run (mount m d bs) t i=run (Pulse.base (origin m d bs.length)) t i :=
    Window.downstream (east _ _ _) _ _ (by unfold origin;unfold span at h;omega)
  rw [cells,g 0 (by decide),carrier]
  refine ⟨?_,rfl⟩
  rw [Pulse.hit,Pulse.mark,g _ (by decide),g _ (by decide),g _ (by decide)]
  exact Pulse.quiet _ _ _

def strip (x : Row) : Word := [x 1,x 0,x (-1),x (-2),x (-3)]

theorem signal (a : 0<m) (h : span m bs+5≤d) :
    strip (run (mount m d bs) (instant d))=(Mode.label (bs.count false)).band := by
  let z := origin m d bs.length
  have p := tail (n:=1) z a h
  have t : z-↑(span m bs)=1-↑(instant d) := by unfold z origin span;omega
  rw [t] at p
  have f (x : Row) (s : Nat) : Cross.view x s (1-↑s) 5=strip (run x s) := by
    simp only [Cross.view,Cross.raw,strip]
    rw [show 1-(↑s:Int)+↑s=1 by omega,show 1-(↑s:Int)-1+↑s=0 by omega,
      show 1-(↑s:Int)-1-1+↑s= -1 by omega,show 1-(↑s:Int)-1-1-1+↑s= -2 by omega,
      show 1-(↑s:Int)-1-1-1-1+↑s= -3 by omega]
  rw [f,Cross.fill,Cross.fill,List.append_nil] at p
  exact p

theorem odd {x : Row} (u : strip x=Mode.odd.band) :
    x 0=false ∧ detector.fires x := by
  simp only [strip,Mode.band,List.cons.injEq] at u
  rw [cells]
  exact ⟨u.2.1,u.2.2.2.1,u.2.2.1,u.2.1⟩

theorem even {x : Row} (u : strip x=Mode.even.band) :
    x 0=false ∧ detector.fires (step x) := by
  simp only [strip,Mode.band,List.cons.injEq] at u
  obtain ⟨a,b,c,e,f,_⟩ := u
  rw [cells]
  refine ⟨b,?_⟩
  change step x (-2)=false ∧ step x (-1)=false ∧ step x 0=false
  simp only [step,show (-2:Int)-1= -3 from rfl,show (-2:Int)+1= -1 from rfl,
    show (-1:Int)-1= -2 from rfl,show (-1:Int)+1=0 from rfl,
    show (0:Int)-1= -1 from rfl,show (0:Int)+1=1 from rfl,a,b,c,e,f]
  decide

theorem report (a : 0<m) (h : span m bs+5≤d) (k : 0<bs.count false) :
    run (mount m d bs) (instant d) 0=false ∧
    (detector.fires (run (mount m d bs) (instant d)) ∨
    detector.fires (run (mount m d bs) (instant d+1))) := by
  have p := signal a h
  rw [Mode.label,if_neg (by omega)] at p
  split at p
  · exact ⟨(odd p).1,Or.inl (odd p).2⟩
  exact ⟨(even p).1,Or.inr (even p).2⟩

theorem alarm (a : 0<m) (h : span m bs+5≤d) :
    detector.eventually (mount m d bs) ↔ 0<bs.count false := by
  constructor
  · rintro ⟨t,u⟩
    apply Classical.byContradiction; intro r
    rw [cells,mount,uniform _ _ (by omega)] at u
    exact Pulse.quiet _ _ _ u
  intro k
  rcases (report a h k).2 with v|v <;> exact ⟨_,v⟩

theorem beat (a : 0<m) (h : span m bs+5≤d) :
    breaks (mount m d bs) ↔ 0<bs.count false := by
  constructor
  · rintro ⟨t,u⟩
    apply Classical.byContradiction; intro r
    rw [mount,uniform _ _ (by omega),carrier,carrier] at u
    have v : ((1:Int)+3*↑(t+5:Nat))%5=(1+3*↑t)%5 := by omega
    rw [v] at u
    exact u rfl
  intro k
  apply Classical.byContradiction; intro u
  have p (j : Nat) : run (mount m d bs) (5*j) 0=true := by
    induction j with
    | zero =>
      have v := Nat.lt_two_pow_self (n:=d)
      exact (before 0 (by have := later d;omega)).2
    | succ j ih =>
      rw [Nat.mul_succ,show run (mount m d bs) (5*j+5) 0=run (mount m d bs) (5*j) 0 from
        Classical.byContradiction (fun t => u ⟨_,t⟩)]
      exact ih
  have g := p (instant d/5)
  rw [show 5*(instant d/5)=instant d by have := later d;omega,(report a h k).1] at g
  contradiction

theorem detects (depth : Nat) (a : 0<m) (h : span m bs+5≤d) (ne : bs≠[])
    (l : bs.count false≤2) :
    Halts CTS.next CTS.halted (Depth.source depth bs) ↔ detector.eventually (mount m d bs) := by
  rw [Second.halts _ ne (show Second.Count.fits .none bs by
    simpa [Second.Count.fits,Second.Count.val] using l),alarm a h]

end Rule30.TrackSpool.Clear
