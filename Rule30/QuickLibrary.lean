import Rule30.QuickMixerClock

/-!
A variable-width version of the prefix certificate. The first
few moves may discard a suffix of the tracked block. Afterwards
the same width can be reused indefinitely.
-/
namespace Rule30.Quick.Seven.Library
open Decade (Rail packed Schedule rewind)
open FiniteDriver (Machine)
open Mixer (mark)

structure Bank where
  width : Nat
  count : Nat
  bits : Nat

def Bank.get (s : Bank) (i : Nat) := (s.bits >>> (s.width*i))%2^s.width
def Fits (x : Nat) (s : Bank) := ∃ i : Fin s.count, x%2^s.width=s.get i.val
def stretch (w x : Nat) (b : Bool) := if b then x+2^w else x

abbrev Link (q : Decade.Pair) (s d : Bank) (key : Nat) :=
  5≤s.width ∧ d.width≤s.width ∧ ∀ i : Fin s.count,
    let x := s.get i.val
    Decade.Matches q x ∧ x%32≠16 ∧
    ∀ b : Bool,
      let k := Lifetime.index key (2*i.val+b.toNat)
      k<d.count ∧ Watched.tick q.1 (stretch s.width x b)%2^d.width=d.get k

private theorem full (x w : Nat) : ∃ b : Bool, x%2^(w+1)=stretch w (x%2^w) b := by
  rw [Nat.pow_succ]
  have r := Nat.mod_lt x (Nat.mul_pos (show 0<2^w by exact Nat.two_pow_pos _) (by decide : 0<2))
  have e : (x%(2^w*2))%2^w=x%2^w := Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)
  by_cases a : x%(2^w*2)<2^w
  · rw [Nat.mod_eq_of_lt a] at e
    exact ⟨false,e⟩
  rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at e
  exact ⟨true,by rw [stretch,if_pos rfl];omega⟩

theorem advance {q : Decade.Pair} {x key : Nat} {s d : Bank}
    (h : Fits x s) (l : Link q s d key) :
    Decade.Matches q x ∧ x%32≠16 ∧ Fits (Watched.tick q.1 x) d := by
  obtain ⟨i,e⟩ := h
  obtain ⟨m,a,g⟩ := l
  have z : Agree x (s.get i.val) s.width := by rw [←e];exact Agree.truncate _ _
  have v := g i
  refine ⟨?_,?_,?_⟩
  · rw [Decade.Matches,z 0 (by omega)]
    exact v.1
  · rw [show x%32=(s.get i.val)%32 from Twenty.equal_mod (n:=5) (fun j b => z j (by omega))]
    exact v.2.1
  obtain ⟨b,t⟩ := full x s.width
  have y := v.2.2 b
  refine ⟨⟨_,y.1⟩,?_⟩
  have r := (Agree.truncate x (s.width+1)).tick q.1
  have j := Twenty.equal_mod (n:=d.width) (fun k f => r k (by omega))
  rw [j,t,e]
  exact y.2

structure Wire where
  time : Nat
  machine : Machine
  schedule : Schedule
  scan : ∀ r, machine.run r=rewind r schedule 0 time

def Wire.of (n : Nat) (f : Schedule) : Wire :=
  ⟨n,Mixer.engine f 0 n,f,Mixer.scan f 0 n⟩

def Wire.stitch (a b : Wire) : Schedule := fun i =>
  if i<a.time then a.schedule i else b.schedule (i-a.time)

private theorem together (a b : Wire) (r : Rail) :
    (a.machine.comp b.machine).run r=rewind r (a.stitch b) 0 (a.time+b.time) := by
  have tail (i n : Nat) :
      rewind r (a.stitch b) (a.time+i) n=rewind r b.schedule i n := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      rw [rewind,rewind,show a.time+i+1=a.time+(i+1) by omega,ih,
        Wire.stitch,if_neg (by omega),Nat.add_sub_cancel_left]
  have seg (i n : Nat) (h : i+n=a.time) :
      rewind r (a.stitch b) i (n+b.time)=rewind (b.machine.run r) a.schedule i n := by
    induction n generalizing i with
    | zero =>
      rw [Nat.zero_add,show i=a.time by omega,rewind, b.scan]
      exact tail 0 _
    | succ n ih =>
      rw [Nat.succ_add,rewind,rewind,ih _ (by omega),
        Wire.stitch,if_pos (by omega)]
  rw [Machine.combine,a.scan,seg _ _ (by omega)]

def Wire.thenDo (a b : Wire) : Wire :=
  ⟨a.time+b.time,a.machine.comp b.machine,a.stitch b,together a b⟩

def Quiet (z : Row) (n : Nat) := ∀ t, t<n → ¬ (Mixer.mark false).fires (run z t)

def Sends (a : Wire) (s d : Bank) :=
  ∀ (r : Rail) {x : Nat}, Fits x s →
    let z := packed (a.machine.run r) x
    Quiet z a.time ∧ ∃ y, Fits y d ∧ run z a.time=packed r y

theorem Sends.trans {a b : Wire} {s d e : Bank}
    (g : Sends a s d) (h : Sends b d e) : Sends (a.thenDo b) s e := by
  intro r x m
  obtain ⟨q,y,t,v⟩ := g (b.machine.run r) m
  obtain ⟨u,z,l,w⟩ := h r t
  simp only [Wire.thenDo,Machine.combine]
  refine ⟨?_,z,l,?_⟩
  · intro i f
    by_cases p : i<a.time
    · exact q i p
    rw [show i=a.time+(i-a.time) by omega,run_add,v]
    exact u _ (by omega)
  rw [run_add,v,w]

theorem verify {n : Nat} {f : Decade.Schedule} {s : Nat → Bank} {key : Nat → Nat}
    (p : ∀ i : Fin n, Link (f i.val) (s i.val) (s (i.val+1)) (key i.val)) :
    Sends (Wire.of n f) (s 0) (s n) := by
  intro r x m
  have a (t : Nat) (l : t≤n) : Fits (Decade.word x f t) (s t) := by
    induction t with
    | zero => exact m
    | succ t ih => exact (advance (ih (by omega)) (p ⟨t,l⟩)).2.2
  have y : Decade.Accepts x f n := fun i l => (advance (a i (by omega)) (p ⟨i,l⟩)).1
  simp only [Wire.of,Mixer.scan]
  refine ⟨?_,_,a _ (by omega),y.final r⟩
  intro i l
  change ¬(Mixer.mark false).fires (run (Decade.start r f n x) i)
  rw [y.run _ _ (by omega),Mixer.fires]
  exact (advance (a i (by omega)) (p ⟨i,l⟩)).2.1

end Rule30.Quick.Seven.Library
