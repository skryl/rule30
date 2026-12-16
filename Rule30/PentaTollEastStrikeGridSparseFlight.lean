import Rule30.PentaTollEastStrikeGridMemoryRoute

/-! The 4096-bit vertical Strike word can be tested with nine samples
on these flights. A 514-tick blank interval rules out every alignment
straddling the boundary. Inside a flight two samples 101 ticks apart
test for the unique missing high on the periodic carrier. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Sparse
open HiddenTile
open ForwardLoom.B75
open HiddenTile.Holly (Phase Code)
open HiddenTile.Holly.Home.Nine (beat)
open HiddenTile.Fir (view)
open Strike (Takes Cmd site)
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 800

def taps (x : Row) (t : Nat) := run x (t+486) site=false ∧
  ∀i : Fin 8,run x (t+(82+505*i.val)) site=true

def blank (x : Row) := ∃d : Nat,d≤72 ∧ ∀t,247+d≤t → t≤760+d → run x t site=false

structure Region (x : Row) (s : Nat) (m : Prop) : Prop where
  cold : blank x
  only : ∀t,t<s → taps x t → (t=959 ∧ m) ∨ s<t+3228

variable {x y : Row} {i : Phase} {k d p r s t : Nat} {post : Code} {m : Prop}

theorem fewer (h : Strike.trace x t) : taps x t := by
  have highs : ∀i : Fin 8,beat 0 (82+505*i.val)=true := by decide +kernel
  exact ⟨(h 486 (by decide)).trans (by decide),fun j =>
    (h _ (by omega : 82+505*j.val<4096)).trans (highs j)⟩

theorem shift (x : Row) (s t : Nat) : taps x (s+t) ↔ taps (run x s) t := by
  simp only [taps,Nat.add_assoc,run_add]

theorem gap (g : Takes x y i k d p post) (b : p≤7) (a : d≤72) : blank x := by
  refine ⟨d,a,?_⟩
  intro t l u
  have c := (Holly.Home.Nine.sent (y:=Holly.Home.cold (Holly.Home.Nine.arm (Strike.depth k)
    (Holly.batch (Holly.Home.Nine.landing false) (Holly.load post y)))) g.2).base
  let w := t-d-247
  let j := site+6*↑p+114
  have e : run (Recurrent.frame (Strike.dock x d p) 19) w j=run (fun _ => false) w j := by
    apply light_cone
    intro z f h
    unfold j site w at f h
    rw [c _ (by omega),Holly.Home.cold,if_neg (by omega)]
  have zero (n : Nat) (j : Int) : run (fun _ => false) n j=false := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih => rw [run,Rule30.step,ih,ih,ih];rfl
  rw [zero,Strike.docked,Strike.dock,Strike.dock,Fir.view_run,←run_add,Fir.view_run,←run_add,view,view] at e
  rwa [show d+(13*19+w)=t by unfold w;omega,
    show -6*↑p+(-6*↑(19:Nat)+j)=site by unfold j;omega] at e

theorem stop (b : blank (run x s)) (h : taps x t)
    (l : t≤s+472) (u : s≤t+3246) : False := by
  obtain ⟨d,a,z⟩ := b
  let j := (s+247+d+422-t)/505
  have p : j<8 := by unfold j;omega
  have g : run x (t+(82+505*j)) site=true := h.2 ⟨j,p⟩
  rw [show t+(82+505*j)=s+(t+(82+505*j)-s) by unfold j;omega,run_add,
    z _ (by unfold j;omega) (by unfold j;omega)] at g
  exact Bool.false_ne_true g

theorem region (g : Takes x y i k d p post)
    (b : p≤7) (a : d≤72) (e : k≤45) (z : p=7 → d=72)
    (q : m ↔ p=7 ∧ i=0) (l : s≤Strike.length k) : Region x s m := by
  refine ⟨gap g b a,?_⟩
  intro t _ h
  by_cases f : t+486<959
  · exact False.elim (stop (s:=0) (gap g b a) h (by omega) (by omega))
  by_cases c : 959+(Strike.length k-3600)<t+587
  · exact .inr (by unfold Strike.length at *;omega)
  let v := t+486-959
  have w : run x (t+587) site=true := h.2 ⟨1,by decide⟩
  have u := h.1
  rw [show t+486=959+v by unfold v;omega,g.sound b a e z _ (by unfold v;omega)] at u
  rw [show t+587=959+(v+101) by unfold v;omega,g.sound b a e z _ (by unfold v;omega)] at w
  split at u
  · rename_i r
    exact .inl ⟨by unfold v at r;omega,q.mpr ⟨r.1,r.2.1⟩⟩
  rw [Strike.periodic d p v] at u
  split at w
  · exact False.elim (Bool.false_ne_true w)
  exact False.elim (Bool.false_ne_true (u.symm.trans w))

theorem Region.append (u : Region x r m) (v : Region (run x r) s False) :
    Region x (r+s) m := by
  refine ⟨u.cold,?_⟩
  intro t l a
  by_cases h : t<r
  · rcases u.only t h a with e|e
    · exact .inl e
    exact False.elim (stop v.cold a (by omega) (by omega))
  have z : taps (run x r) (t-r) := by
    rw [←shift,show r+(t-r)=t by omega]
    exact a
  rcases v.only _ (by omega) z with ⟨_,f⟩|e
  · exact False.elim f
  exact .inr (by omega)

theorem extend (cs : List Cmd) (u : Region x r m)
    (g : Holly.Held (run x r) (Strike.pack cs y) i) :
    Region x (r+Strike.elapsed cs) m := by
  induction cs generalizing i r with
  | nil => exact u
  | cons c cs ih =>
    rw [Strike.pack] at g
    have a := Strike.launch c (y:=Strike.pack cs y) g
    have l := Strike.short c
    have v : Region (run x r) (Strike.duration c) False :=
      region a (by omega) (by omega) (Nat.le_of_lt_succ c.2.isLt) (by omega)
        ⟨False.elim,fun h => (by have := h.1;omega)⟩ (Nat.le_refl _)
    have w := (Strike.ordinary c (y:=Strike.pack cs y) g).2
    rw [←run_add] at w
    rw [Strike.elapsed,←Nat.add_assoc]
    exact ih (u.append v) w

theorem train {cs : List Cmd} (h : Memory.Launch x (Strike.pack cs y) i) :
    Region (run x 19) (14896+Strike.elapsed cs) (i=0) := by
  have r : Region (run x 19) 14896 (i=0) :=
    region h (by decide) (by decide) (by decide) (fun _ => rfl) (by simp) (by decide)
  have p : Holly.Held (run (run x 19) 14896) (Strike.pack cs y) (Memory.start i) := by
    have f := h.read (by rw [Meter.spinCost])
    rw [Meter.spinApply] at f
    exact f
  exact extend (y:=y) cs r p

end Rule30.Penta.Toll.East.StrikeGrid.Sparse
