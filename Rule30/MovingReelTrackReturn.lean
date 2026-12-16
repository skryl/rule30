import Rule30.MovingReelTrackSwitch

/-!
No launch wait for the one-site version. Every tick, including the
transient following the initial phase bit, uses the ordinary strobe.
-/
namespace Rule30.MovingReel.Track
open DoubleRelay.Bobbin.Weave (State)

def window (k : Nat) := if k<21 then view (warm k) else ports true ((6+(k-21))%11)

def rise (k : Nat) : Nat :=
  match k with
  | 0 => 3
  | 3 | 14 => 1
  | 4 | 15 => 2
  | 6 | 17 => 3
  | _ => 5

private theorem startup (k : Fin 21) :
    (window k.val).1=true → 0<rise k.val ∧ rise k.val≤7 ∧
    window (k.val+rise k.val)=(true,device.turn (window k.val).2) ∧
    ∀i : Fin 8,0<i.val → i.val<rise k.val → (window (k.val+i.val)).1=false := by
  decide +revert +kernel

theorem trace (t : Nat) : view (run (pin false) t)=window t := by
  rw [window]
  split
  · exact warm_view (by omega)
  conv => lhs;rw [show t=21+(t-21) by omega,warm_model]

theorem oneNext {t : Nat} (l : t<21) (r : strobe (run (pin false) t)=true) :
    ∃d,Next (run (pin false) t) d := by
  have e := startup ⟨t,l⟩
  have f := trace t
  obtain ⟨a,b,c,q⟩ := e ((congrArg Prod.fst f).symm.trans r)
  dsimp only at a b c q
  refine ⟨_,a,b,?_,?_⟩
  · rw [←run_add,trace,show read (run (pin false) t)=(window t).2 from congrArg Prod.snd f]
    exact c
  intro i g h
  rw [←run_add]
  exact (congrArg Prod.fst (trace (t+i))).trans (q ⟨i,by omega⟩ g h)

theorem matchNext {x y : Row} (h : ∀t,view (run x t)=view (run y t)) {d : Nat}
    (g : Next y d) : Next x d := by
  have f : read x=read y := congrArg Prod.snd (h 0)
  exact ⟨g.1,g.2.1,by rw [h,f];exact g.2.2.1,
    fun i l b=>(congrArg Prod.fst (h i)).trans (g.2.2.2 i l b)⟩

theorem sameTail (t k : Nat) :
    view (run (run (pin false) (21+t)) k)=view (run (run (start true) (6+t)) k) := by
  rw [←run_add,←run_add,Nat.add_assoc,warm_model,snapshot,Nat.add_assoc]

theorem switch (b : Bool) : Executes (pin b) (short b) := by
  cases b
  · refine ⟨by decide +kernel,?_⟩
    intro t q
    by_cases l : t<21
    · exact oneNext l q
    obtain ⟨i,rfl⟩ := show ∃i,t=21+i from ⟨t-21,by omega⟩
    have d : strobe (run (pin false) (21+i))=strobe (run (start true) (6+i)) :=
      congrArg Prod.fst (sameTail i 0)
    obtain ⟨k,m⟩ := (simulate true).next _ (d.symm.trans q)
    exact ⟨_,matchNext (sameTail i) m⟩
  refine ⟨by decide +kernel,?_⟩
  intro t q
  rw [←idle 0,←run_add] at q ⊢
  exact (simulate false).next _ q

theorem oneSite (k : Nat) :
    let z := run (start false) (7+11*k)
    view z=(true,short true) ∧
    Executes z (short true) ∧ Executes (Spark.altered z) (short false) ∧
    Next z 4 ∧ Next (Spark.altered z) 3 := by
  dsimp only
  rw [idle]
  have e : Spark.altered (pin true)=pin false := by
    funext j
    by_cases q : j=9
    · rw [q,Spark.altered,Rotor.Front.Pair.Compass.Growth.replace,if_pos rfl,pin_site,pin_site];rfl
    rw [Spark.altered,Rotor.Front.Pair.Compass.Growth.replace,if_neg q,pin_rest false q]
  rw [e]
  refine ⟨(switch true).origin,switch true,switch false,?_,?_⟩
  · rw [←idle 0]
    refine ⟨by decide,by decide,?_,?_⟩
    · rw [←run_add,snapshot,show read (run (start false) (7+11*0))=(ports false 7).2 from
        congrArg Prod.snd (snapshot false 7)]
      decide +kernel
    intro i l u
    rw [←run_add]
    have f := congrArg Prod.fst (snapshot false (7+11*0+i))
    exact f.trans ((by decide +kernel : ∀j : Fin 4,0<j.val →
      (ports false ((7+11*0+j.val)%11)).1=false) ⟨i,u⟩ l)
  refine ⟨by decide,by decide,?_,?_⟩
  · rw [trace];decide +kernel
  intro i l u
  exact (congrArg Prod.fst (trace i)).trans
    ((by decide +kernel : ∀j : Fin 3,0<j.val → (window j.val).1=false) ⟨i,u⟩ l)

end Rule30.MovingReel.Track
