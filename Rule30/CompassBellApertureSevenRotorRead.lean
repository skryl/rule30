import Rule30.CompassBellApertureSevenRotorReader

namespace Rule30.Watched.Control.Seven.Edge.Rotor
open Octo (State)
open FeedRail

def periods (l : Bool) (i : State) := (Octo.delay i+84*l.toNat-149+69)/70
def ticks (l : Bool) (i : State) := 149+70*periods l i-(Octo.delay i+84*l.toNat)

set_option maxHeartbeats 40000000
set_option maxRecDepth 30000

theorem bounds (i : State) : 154≤Octo.delay i ∧ Octo.delay i≤231 ∧ Octo.delay i%7=0 := by decide +revert +kernel

theorem sliced (l : Bool) (i : State) :
    periods l i≤3 ∧ Octo.delay i+84*l.toNat+ticks l i=149+70*periods l i ∧
    sliceCheck (periods l i) (ticks l i) (span l i) (word l i)=true := by decide +revert +kernel

theorem blank : Prefix (wall 2) (span true 4) (word true 4) := by
  have e : ∀ i : Fin 28,wall 2 (1+↑i.val)=(word true 4).testBit i.val := by decide +kernel
  exact fun j u => e ⟨j,u⟩

variable {r d : Nat} {s : Row}

theorem Loaded.late (h : Loaded s r) (a : d+140≤70*r) (b : d%7=2) :
    Prefix (run s d) (span true 4) (word true 4) := by
  obtain ⟨x,u,v⟩ := h.replace (d+30)
  have q := (u.delayed (r-2)).2
  have l : Stable (row (train (r-2) x)) := fun _ e => left _ _ e
  have g := Duet.Loop.naturalLeft (d:=d) l (fun j t => q j (by omega))
  intro j w
  have k : span true 4=28 := rfl
  rw [cone v _ _ (by omega),show r=2+(r-2) by omega,←trainAdd,shiftTrain 2,
    moved,shift,g _ (by omega),←blank j w,wall,wall,b,
    show (1+↑j-↑(15*2:Nat):Int)%15=(1+↑j)%15 by omega]

theorem Loaded.read (h : Loaded s r) (v : 3≤r) (i : State) (l : Bool)
    (e : d+Octo.delay i+84*l.toNat=70*r+149) :
    Prefix (run s d) (span l i) (word l i) := by
  obtain ⟨a,b,t⟩ := sliced l i
  have c := bounds i
  have p := h
  rw [show r=periods l i+(r-periods l i) by omega] at p
  have g := Loaded.carry (n:=r-periods l i) p
  have z : d=70*(r-periods l i)+ticks l i := by omega
  rw [z]
  exact g.slice (fun j w => h.first.2 j (by omega)) t

theorem Loaded.early (h : Loaded s r) (g : Gate) (v : 70*r<d) :
    First (paste (delayRail (reader g) 0 d) s) (70*r) := by
  obtain ⟨k,a⟩ : ∃ k,d=70*r+(k+1) := ⟨d-70*r-1,by omega⟩
  have e := prelude (delayRail (reader g) 0 (k+1)) (d:=0) h.ready h.first.2
  rw [a,splitRail (show 70*r%7=0 by omega)]
  apply e.report
  have w := h.first.1
  rw [Watched.alarm_iff] at w ⊢
  rw [paste,if_pos (by decide),paste,if_neg (by decide),delayRail]
  exact ⟨rfl,w.2⟩

def value (i : State) (g : Gate) (k n : Nat) :=
  if k<n then true else if n=k then tie g i else below g

def wait (r d k n : Nat) := if k<n then 70*r else d+41

theorem Loaded.result (h : Loaded s r) (v : 3≤r) (i : State) (g : Gate) (k n : Nat)
    (e : d+Octo.delay i+84*k=70*r+149+84*n) :
    Result (paste (delayRail (reader g) 0 d) s) (value i g k n) (wait r d k n) := by
  obtain ⟨u,l,b⟩ := bounds i
  unfold value wait
  by_cases p : k<n
  · rw [if_pos p,if_pos p]
    exact h.early g (by omega)
  rw [if_neg p,if_neg p]
  have w := prelude (reader g) (d:=0) (n:=d) h.ready (fun j t => h.first.2 j (by omega))
  by_cases z : n=k
  · rw [if_pos z]
    exact choice g false i w (h.read v i false (by simp only [Bool.toNat_false];omega))
  rw [if_neg z]
  by_cases m : n+1=k
  · exact choice g true i w (h.read v i true (by simp only [Bool.toNat_true];omega))
  exact choice g true 4 w (h.late (by omega) (by omega))

end Rule30.Watched.Control.Seven.Edge.Rotor
