import Rule30.HiddenTileHollyQueue

/-! The long interval of period-101 stock at each launch pins
a single finite temporal word, regardless of the program. -/
namespace Rule30.HiddenTile.Holly.Home

open Rotor.Front.Pair.Compass (stock bit)

def anchor (k : Nat) := period*k+965
def found (x : Row) (t : Nat) := ∀u,u<18080 → run x (t+u) sensor=beat 0 u

variable {x y : Row} {i : Value} {f : Feed} {m : Map} {k d t : Nat}

theorem Cycle.blank (g : Cycle x i m y) : run x 902 sensor=false := by
  have a := (sent (y:=cold (arm 5752 (tail m y))) g).base
  have e : run (Recurrent.frame x 25) 577 (-700)=run (fun _ => false) 577 (-700) := by
    apply light_cone
    intro j l u
    rw [a _ (by omega),cold,if_neg (by omega)]
  have b (n : Nat) (j : Int) : run (fun _ => false) n j=false := by
    induction n generalizing j with
    | zero => rfl
    | succ n ih => rw [run,step,ih,ih,ih];rfl
  rw [b] at e
  rw [show 902=13*25+577 by decide,resume]
  exact e

theorem Aligned.blank (g : Aligned x f 0 i) (k : Nat) :
    run x (period*k+902) sensor=false := by
  rw [run_add]
  exact (g.stage k).blank

theorem Aligned.hears (g : Aligned x f 0 i) (k : Nat) (u : Nat) (l : u≤52117) :
    run x (anchor k+u) sensor=beat (label (state f 0 i k)) u := by
  have b := (g.stage k).signal.free.hears (t:=u) (by unfold rail;omega)
  rw [start,Fir.view_run,Fir.view,orbit,←run_add _ (period*k),←run_add] at b
  exact b

set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

private theorem headTest : ∀v : Fin 109,∀b : Value,
    (∀j : Fin 8,beat b (v.val+(319+j.val))=beat 0 (319+j.val)) → v.val=0 ∧ b=0 := by
  decide +kernel

private theorem phaseTest : ∀v : Fin 101,
    (∀j : Fin 8,beat 0 (v.val+(327+j.val))=beat 0 (327+j.val)) → v.val=0 := by
  decide +kernel

private theorem harmonic (b a : Value) (u v : Nat) (l : u≠326) (r : v≠326)
    (h : u%101=v%101) : beat b u=beat a v := by
  rw [beat,beat,if_neg (by omega),if_neg (by omega),stock,stock]
  exact bit.same (by omega)

theorem sync (i : Value) (s : Nat)
    (h : ∀j : Fin 8,beat i (s+(319+j.val))=beat 0 (319+j.val)) :
    s=0 ∧ i=0 := by
  by_cases l : s<8
  · exact headTest ⟨s,by omega⟩ i h
  let v : Fin 109 := ⟨8+(s-8)%101,by omega⟩
  have q : v.val=8+(s-8)%101 := rfl
  have u : ∀j : Fin 8,beat i (v.val+(319+j.val))=beat 0 (319+j.val) := by
    intro j
    rw [←h j]
    exact harmonic _ _ _ _ (by omega) (by omega) (by omega)
  have := (headTest v i u).1
  omega

theorem conflict (i : Value) (a : 0<d)
    (h : ∀j : Fin 8,beat 0 (d+(327+j.val))=beat i (327+j.val))
    (z : 63≤d → beat 0 (d-63)=false) : False := by
  have p : d%101=0 := by
    apply phaseTest ⟨d%101,by omega⟩
    intro j
    dsimp only
    rw [←show beat i (327+j.val)=beat 0 (327+j.val) from
      harmonic _ _ _ _ (by omega) (by omega) rfl,←h j]
    exact harmonic _ _ _ _ (by omega) (by omega) (by omega)
  have u := harmonic 0 0 (d-63) 38 (by omega) (by decide) (by omega)
  rw [z (by omega),show beat 0 38=true by decide] at u
  contradiction

theorem Aligned.excluded (g : Aligned x f 0 i) (h : found x t)
    (a : t<anchor k) (l : anchor k≤t+17745) : False := by
  let v := anchor k-t
  have e : t+v=anchor k := by unfold v;omega
  apply conflict (label (state f 0 i k)) (d:=v) (by omega)
  · intro j
    rw [←h _ (by omega),←Nat.add_assoc,e,g.hears _ _ (by omega)]
  intro r
  rw [←h _ (by omega),show t+(v-63)=period*k+902 by unfold anchor at *;omega,g.blank]

theorem Aligned.decode (g : Aligned x f 0 i) (t : Nat) :
    found x t ↔ ∃k,t=anchor k ∧ state f 0 i k=4 := by
  constructor
  · intro h
    have l : 965≤t := by
      apply Decidable.byContradiction
      intro q
      exact g.excluded h (k:=0) (by unfold anchor;omega) (by unfold anchor;omega)
    let k := (t-965)/period
    have a : anchor k≤t ∧ t<anchor (k+1) := by unfold k anchor period;omega
    have b : t≤anchor k+51791 := by
      apply Decidable.byContradiction
      intro q
      exact g.excluded h a.2 (by unfold anchor period at *;omega)
    have w := sync (label (state f 0 i k)) (t-anchor k) (by
      intro j
      rw [←g.hears _ _ (by omega),←Nat.add_assoc,Nat.add_sub_of_le a.1]
      exact h _ (by omega))
    exact ⟨k,by omega,distinct _ _ w.2⟩
  rintro ⟨k,rfl,e⟩
  intro j l
  rw [g.hears _ _ (by omega),e]
  rfl

end Rule30.HiddenTile.Holly.Home
