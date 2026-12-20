import Rule30.LampStopStationPath

/-!
The previous gate's result is needed to produce the next terminal
input. The input changes in place on the last tick before use. This
is a diagnostic on the same stationary site for every delayed break.
-/
namespace Rule30.LampStop.Station
open Quick Quick.Stop Quick.Stop.Free Quick.Stop.Free.Port
open Packet Plan.Packed
open Quick.Stop.Free.Port.Map.Ten (Break)
set_option Elab.async false
set_option maxHeartbeats 3000000

variable {x y u : Row} {k t : Nat}

/-- A low in the latch blocks the next A, independently of all
sites east of the latch. -/
theorem inhibits (o : Output x y) (g : y 22=false) : run y 10 21=false := by
  have edge : Has y (-8+↑(30:Nat)) 1 0 := by
    intro i hi
    rw [show i=0 by omega]
    exact g.symm
  obtain ⟨q,v,f⟩ := Quick.Seven.Library.Steer.Cone.choices (t:=10) (m:=20)
    (s:=[0x3bd2f,0x6bd2f]) (o.frame.append edge) (by decide +kernel)
  refine (f 19 (by decide)).symm.trans ?_
  simp only [List.mem_cons,List.not_mem_nil,or_false] at v
  rcases v with rfl|rfl <;> decide

theorem feedback (h : Primed x) (e : eligible x k) (l : 3≤k) :
    force x k false (11*(k+1)+2) 21=false := by
  rw [(changed h e l false).after _ (by omega),show 11*(k+1)+2-(11*k+3)=10 by omega]
  exact inhibits (changed h e l false).out rfl

/-- Diagnostic inversion of A alone when the ordinary input is high.
Both B and C are untouched, even when this makes the rails illegal. -/
def down (u : Row) : Row := fun i => if i=21 then false else u i

def cancel (x : Row) (k : Nat) : Recording :=
  let s := 11*k+2
  fun t => if t<s then run x t else run (down (run x s)) (t-s)

theorem single (x : Row) (k : Nat) (i : Int) :
    cancel x k (11*k+2) i=if i=21 then false else run x (11*k+2) i := by
  unfold cancel
  rw [if_neg (by omega),Nat.sub_self,run,down]

private theorem blocked (h : Primed x) (u : Row)
    (same : ∀ i≤20,u i=run x 2 i) (e : u 21=false) :
    Armed (run u 9) ∧ ∀ j<2,trial (run u 9) j=false := by
  have l : Has u (-9) 30 0x21e978e5 := fun i hi =>
    (header h i hi).trans (same _ (by omega)).symm
  have r : Has u (-9+↑(30:Nat)) 1 0 := by
    intro i hi
    rw [show i=0 by omega]
    exact e.symm
  have c : Has (run u 9) 0 19 0x4b51d :=
    (Quick.Seven.Library.Steer.Cone.sound (t:=9) (m:=19) (l.append r)
      (by decide +kernel)).replace (by decide) (by decide)
  have localEq (i : Int) (hi : i≤10) : run u 9 i=run x 11 i := by
    rw [show (11:Nat)=2+9 by decide,run_add]
    exact light_cone (fun j _ _ => same _ (by omega))
  have z := h.armed.reset h.wait
  have a : Armed (run u 9) := by
    refine ⟨fun i => (localEq _ (by omega)).trans (z.1 _),?_⟩
    rw [←z.2]
    apply Twenty.equal_mod (n:=6)
    intro i hi
    rw [low_bit _ (by omega),low_bit _ (by omega),localEq _ (by omega)]
  have w : Has (run u 9) (-4) 4 3 := by
    have table : ∀ i : Fin 4, (3:Nat).testBit i.val=(field 0 (4-i.val)).1 :=
      by decide +kernel
    intro i hi
    rw [table ⟨i,hi⟩,show (-4:Int)+↑i= -↑(4-i:Nat) by omega,a.1]
  have v : Has (run (run u 9) 11) 7 5 10 :=
    (Quick.Seven.Library.Steer.Cone.sound (t:=11) (m:=5) (w.append c)
      (by decide +kernel)).replace (by decide) (by decide)
  have off (f : Row) (s : Has f 7 5 10) : hit f=false := by
    have p : word f=10 := by
      change (low (move _) >>> 7)%2^5=10%2^5
      apply Twenty.equal_mod
      intro i hi
      rw [Nat.testBit_shiftRight,low_bit _ (by omega),move,
        show (1:Int)+↑(7+i:Nat)-1=7+↑i by omega,←s _ hi]
    rw [hit,p]
    decide
  refine ⟨a,?_⟩
  intro j hj
  rcases show j=0 ∨ j=1 by omega with rfl|rfl
  · apply off (run u 9)
    intro i hi
    rw [show (7:Int)+↑i=0+↑(7+i:Nat) by omega,←c _ (by omega)]
    exact (show ∀ i : Fin 5,(10:Nat).testBit i.val=(0x4b51d:Nat).testBit (7+i.val)
      by decide) ⟨i,hi⟩
  exact off _ v

theorem veto (h : Primed x) (e : eligible x k) (l : t<due k+11) :
    cancel x k t 3=idle t := by
  have a := h.visit e
  have s (i : Int) (hi : i≤20) : down (run x (11*k+2)) i=run (run x (11*k)) 2 i := by
    rw [down,if_neg (by omega),run_add]
  unfold cancel
  by_cases p : t<11*k
  · rw [if_pos (by omega),h.running e p]
  have q (v : t<11*(k+1)) : run x t 3=idle t := by
    have b := a.armed.through (k:=1) (t:=t-11*k)
        (fun j z => by rw [show j=0 by omega];exact a.wait) (by omega)
    rw [←run_add,Nat.add_sub_of_le (by omega : 11*k≤t),idle,
        show (t-11*k)%11=t%11 by omega] at b
    exact b
  split
  · exact q (by omega)
  next b =>
    by_cases small : t<11*(k+1)
    · have same : run (down (run x (11*k+2))) (t-(11*k+2)) 3 =
        run (run x (11*k+2)) (t-(11*k+2)) 3 :=
        light_cone (fun _ _ _ => if_neg (by omega))
      rw [same,←run_add,Nat.add_sub_of_le (by omega),q small]
    obtain ⟨z,m⟩ := blocked a _ s rfl
    rw [show t-(11*k+2)=9+(t-11*(k+1)) by omega,run_add,
      z.through m (by unfold due at l;omega),idle,idle,show (t-11*(k+1))%11=t%11 by omega]


/-- At every delayed issue two successive latch results flank
the intermediate high. The three comparisons start separately
from the original orbit. -/
structure Loop (x : Row) (k : Nat) : Prop where
  first : G x k=true
  cleared : run x (11*k+6) 22=false
  previous : run x (11*(k+1)+1) 21=false
  read : A x (k+1)=true
  second : C x (k+1)=true
  overwritten : G x (k+1)=false
  report : Break (run x) (due (k+1))
  early : Break (force x k false) (due k)
  lost : force x k false (11*(k+1)+2) 21=false
  inverted : cancel x (k+1) (11*(k+1)+3) 22=true
  blockedInput : ∀ t<due (k+1)+11,cancel x (k+1) t 3=idle t
  blockedLatch : ∀ t<due (k+1)+11,force x (k+1) true t 3=idle t

private theorem earlier (h : Primed x) (e : First (issued x) k) (l : 3≤k) :
    run x (11*k+1) 21=false := by
  have p : run x (11*k) 20=true := ((start (h.visit e.2)) 31 (by decide)).symm
  have q : run x (11*k) 21=true := by
    have b := Port.bit (run x (11*k)) (i:=0) (by decide)
    change (Map.Wave.value x k).testBit 0=run x (11*k) 21 at b
    rw [←b]
    rcases Map.Wave.classify h e.2 l with m|m
    · exact False.elim (launch e m.2)
    rcases m.1 with a|a <;> rw [a] <;> decide
  rw [run,step,show (21:Int)-1=20 by decide,p,q]
  simp [localRule]

theorem loop (h : Primed x) (e : First (issued x) (k+1)) (l : 3≤k) : Loop x k := by
  have p : eligible x k := fun j hj => e.2 j (by omega)
  have m := e.2 k (by omega)
  have a := decision h p l
  rw [m] at a
  have b := decision h e.2 (by omega)
  rw [e.1] at b
  have r := (ordinary h e.2 (by omega)).2.2.1
  rw [e.1] at r
  have r' := r.symm
  rw [Bool.and_eq_true] at r'
  obtain ⟨u,v⟩ := r'
  refine ⟨a,(rewritten h e.2 l).2.2.2.1,earlier h e (by omega),u,v,b,
    (physical h e.2 (by omega)).2.1 u v,(control h p l).1,feedback h p l,?_,
    fun _ lt => veto h e.2 lt,(control h e.2 (by omega)).2.2⟩
  unfold cancel
  rw [if_neg (by omega),show 11*(k+1)+3-(11*(k+1)+2)=1 by omega]
  change step _ 22=true
  rw [step,show (22:Int)-1=21 by decide,show (22:Int)+1=23 by decide]
  unfold C at v
  simp [run,down,localRule]
  exact Or.inr v

end Rule30.LampStop.Station
