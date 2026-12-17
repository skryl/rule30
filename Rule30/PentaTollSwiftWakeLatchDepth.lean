import Rule30.PentaTollSwiftWakeLatchContact

/-!
At least one of each sufficiently late pair of consecutive switches
is on a ray of period exceeding any prescribed power of two. This
holds for each individual enabled input and the same stationary
alarm. Changing only that generated bit would reverse both the next
returned bit and every subsequent eligible report. The comparison
is diagnostic. It does not direct the operation or detector.
-/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Latch
open Transit.Front (Rays)
open Rotor.Front.Pair.Compass.Pulse (dark)
open Depth (Cross ray)
open Switch (flip7)
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

variable {x : Row} {q : Bool} {n k : Nat}

theorem western (h : Ready x q true) (m : Nat) (j : Int) (l : j<0) :
    run x (time m) j=x j := ((again h m).base j l).trans (h.base j l).symm

theorem opposite (h : Ready x q true) (m : Nat) :
    run x (time (m+1)) 7≠run x (time m) 7 := by
  rw [(launch h m).2.2.1,(launch h (m+1)).2.2.1,toggle]
  simp

private theorem noReturn (h : Ready x q true) (d : Nat) (p : 0<d) :
    Ruler.frame x d≠x := by
  intro g
  have mul (m : Nat) : Ruler.frame x (m*d)=x := by
    induction m with
    | zero => simp [Ruler.origin]
    | succ m ih => rw [Nat.succ_mul,Ruler.add,ih,g]
  have a : Ruler.frame x (time d)=x := mul 139074
  have shift (t : Nat) : run x (time d+t) 7=run x t (7-↑(time d)) := by
    have f := congrFun (Ruler.add x (time d) t) (7-↑(time d)-↑t)
    rw [a,Ruler.frame,Ruler.frame,show (7:Int)-↑(time d)-↑t+↑(time d+t:Nat)=7 by omega,
      Int.sub_add_cancel] at f
    exact f
  apply opposite h d
  have v : run x (time d) 7=x (7-↑(time d)) := shift 0
  rw [show time (d+1)=time d+time 1 by unfold time;omega,shift,v]
  exact western h 1 _ (by unfold time;omega)

theorem digits (q : Bool) : ∃ r,Rays (row q true) 1 r := by
  have z : Clear (row q true) 7 := by
    intro i l
    rw [row,Toll.row,if_neg (by omega),if_neg (by omega)]
  have pick (i : Nat) : ∃ j,Rightmost (Ruler.frame (row q true) (1*2^i)) (row q true) j := by
    rw [Nat.one_mul]
    apply exists_rightmost (noReturn (seeded q true) _ (Nat.two_pow_pos i)) (r:=7)
    exact fun j l => ((dark z _).2 j l).trans (z j l).symm
  exact ⟨fun i => Classical.choose (pick i),fun i => Classical.choose_spec (pick i)⟩

private theorem old (h : Ready x q true) (l : 2^n≤k) :
    Ruler.frame x (time (k-2^n)) (ray 7 (time k))=
      x (7-↑(139074*2^n:Nat)) := by
  have v := Nat.two_pow_pos n
  rw [Ruler.frame,ray,show (7:Int)-↑(time k)+↑(time (k-2^n))=
      7-↑(139074*2^n:Nat) by unfold time;omega]
  exact western h _ _ (by omega)

theorem crossingPair (h : Ready x q true) (l : 2^n≤k) :
    Cross x 7 (time k) n ∨ Cross x 7 (time (k+1)) n := by
  have p (u : Nat) (f : 2^n≤u)
      (g : x (7-↑(139074*2^n:Nat))≠run x (time u) 7) :
      Cross x 7 (time u) n := by
    refine ⟨time (u-2^n),139074,by unfold time;omega,?_⟩
    rw [old h f]
    exact g
  by_cases e : x (7-↑(139074*2^n:Nat))=run x (time k) 7
  · exact .inr (p _ (by omega) (fun g => opposite h k (g.symm.trans e)))
  exact .inl (p _ l e)

/-- Every switch below is on the same unedited orbit. The final
conjunct compares the response to the other valid switch setting. -/
theorem repeated (q : Bool) (n L : Nat) :
    let x := machine.row [q,true]
    ∃ m,L≤time m ∧
      let y := run x (time m)
      (∃ d,n<d ∧ ∀ p,Depth.Period x (ray 7 (time m)) p ↔ 2^d ∣ p) ∧
      y 5=true ∧ y 6=false ∧ run y 1 6=(!y 7) ∧ run y 69537 5=run y 1 6 ∧
      run y 139074 7=run y 1 6 ∧
      (Toll.plate.fires (run y 11235) ↔ y 7=true) ∧
      run (flip7 y) 139074 7=(!run y 139074 7) ∧
      ∀ j,Toll.plate.fires (run (flip7 y) (time j+11235)) ↔
          ¬Toll.plate.fires (run y (time j+11235)) := by
  rw [installed]
  have h := seeded q true
  obtain ⟨r,v⟩ := digits q
  obtain ⟨m,f,e⟩ : ∃ m,L≤time m ∧ Cross (row q true) 7 (time m) n := by
    have p := Nat.two_pow_pos n
    rcases crossingPair h (show 2^n≤2^n+L by omega) with g|g
    · exact ⟨_,by unfold time;omega,g⟩
    exact ⟨_,by unfold time;omega,g⟩
  obtain ⟨a,b,c,_,w,t,_,s⟩ := loop h m
  rw [run_add _ (time m) 1] at c
  rw [run_add _ (time m) 69537,run_add _ (time m) 1] at w
  rw [run_add _ (time m) 139074,run_add _ (time m) 1] at t
  rw [run_add _ (time m) 11235] at s
  exact ⟨m,f,e.exactPeriod v,a,b,c,w,t,s,(immediate h m).2.2,reversed h m⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Wake.Latch
