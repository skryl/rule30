import Rule30.WatchHeadCanalPatch

/-! One bit separates launch and lock. A low is final regardless of
the entire eastern continuation. A high needs two zeros after it. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Pilot
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Packet

variable {x : Row} {b : Int}

private def block : Nat → Stage → List Stage → Bool
  | t,d,[] => decide (11≤d.width) && d.free.all (fun v => sleeps t (d.val v))
  | t,d,e::es => d.valid e t && block (t+1) e es

private theorem dark {d : Stage} {ds : List Stage} {t : Nat} (h : Lower x b t)
    (p : d.holds x b) (q : block t d ds=true) : Off x b := by
  induction ds generalizing x t d with
  | nil =>
    obtain ⟨y,hy,u⟩ := p
    rw [block,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at q
    have k := q.2 y hy
    rw [sleeps,decide_eq_true_eq] at k
    apply Locked.forever (t:=t)
    refine ⟨h,d.val y%2^11,k,?_⟩
    intro i hi
    rw [Nat.testBit_mod_two_pow,decide_eq_true hi,Bool.true_and]
    exact u i (by omega)
  | cons e es ih =>
    rw [block,Bool.and_eq_true] at q
    obtain ⟨a,f,k⟩ := Stage.advance h p q.1
    have w : trace x b t 1 := by
      exact ⟨fun i hi => by rw [show i=0 by omega];exact ⟨h,a⟩,f⟩
    exact w.off (ih f k q.2)

private def high : Stage := ⟨27,0x18897c8,[8]⟩
private def highPath : List Stage :=
  [⟨27,0x2ddf07d,[28,60]⟩,
   ⟨27,0x6441884,[6,38]⟩,
   ⟨27,0x3ee2dce,[10,42,58]⟩,
   ⟨27,0x4236473,[11,27,43,59]⟩,
   ⟨27,0x6753e9c,[8,24,40,56]⟩,
   ⟨27,0x395c2e6,[13,29,45,61]⟩,
   ⟨27,0xf4663a,[5,21,37,53]⟩,
   ⟨27,0x516bb4a,[13,21,45,53,61]⟩,
   ⟨27,0x5b2897b,[4,20,36,52]⟩,
   ⟨27,0x49edf08,[15,23,47,55,63]⟩,
   ⟨27,0x7e2419c,[0,16,32,48]⟩,
   ⟨27,0x37e2e7,[1,25,33,49,57]⟩,
   ⟨27,0x4503638,[3,15,27,35,47,51]⟩,
   ⟨27,0x6d8534d,[4,8,16,28,32,36,40,48,52]⟩,
   ⟨27,0x24cdd74,[7,15,23,25,29,39,45,47,49,57,61,63]⟩,
   ⟨27,0x3f74516,[1,5,9,15,17,27,33,37,41,47,49,57]⟩,
   ⟨27,0x116db3,[3,9,13,15,17,27,31,33,35,41,45,47,49,51,59,61,63]⟩,
   ⟨27,0x43b249c,[1,5,9,17,21,27,29,31,33,37,41,47,49,51,53,59,63]⟩,
   ⟨27,0x649ffe6,[0,2,4,8,12,20,26,28,30,32,34,36,40,44,46,50,52,58,60,62]⟩,
   ⟨27,0x3fe003a,[1,2,6,7,10,15,23,29,30,33,34,38,39,42,45,47,49,54,55,61,63]⟩,
   ⟨26,0x3004a,[2,6,7,10,15,18,23,34,38,39,47,50,54,55]⟩,
   ⟨25,0x580fb,[3,14,19,22,35,38,46,51,54,62]⟩,
   ⟨24,0xcc108,[6,11,38,43,54,59]⟩,
   ⟨23,0x17639c,[19,22,38,51,54]⟩,
   ⟨22,0x3134e7,[38,54,59]⟩,
   ⟨22,0x1bd738,[8,18,58]⟩,
   ⟨22,0x2851cd,[11,28,31,60,63]⟩,
   ⟨22,0x2cda74,[0,7,24,32,39,56]⟩,
   ⟨22,0x274b96,[1,8,13,33,40,45,49,56]⟩,
   ⟨22,0x3978f3,[2,13,20,26,29,34,36,45,50,52,61]⟩,
   ⟨22,0xf0d1c,[4,6,10,20,23,30,36,38,42,52,54,55,63]⟩,
   ⟨21,0x1195a6,[3,6,22,28,35,38,44,54,60]⟩,
   ⟨21,0x1af4ba,[4,7,10,18,36,39,42,50,52,58]⟩,
   ⟨21,0xa178a,[8,10,15,23,26,30,40,42,47,56,58,62,63]⟩,
   ⟨20,0xb30db,[2,7,23,25,34,55,57]⟩,
   ⟨20,0x9d948,[6,8,14,16,38,40,46,48,54]⟩,
   ⟨20,0xe4f7c,[10,18,25,29,34,42,45,50,57,58,61]⟩,
   ⟨20,0x3f107,[4,10,14,26,30,36,42,46,54,58,62]⟩,
   ⟨20,0x41b88,[3,11,14,19,27,35,43,46,51,59,62]⟩,
   ⟨19,0x628dd,[7,10,18,39,42,50,58]⟩,
   ⟨19,0x36d44,[8,10,26,30,40,42,56,58,62]⟩,
   ⟨19,0x5256e,[3,11,12,27,28,35,43,44,59,60]⟩,
   ⟨19,0x5fd23,[4,7,8,23,24,36,39,40,52,55,56]⟩,
   ⟨19,0x405f4,[8,13,15,16,23,29,40,45,47,48,56,61,63]⟩,
   ⟨19,0x60c16,[0,4,13,16,20,25,29,32,36,45,48,52,57,61]⟩,
   ⟨19,0x31632,[1,4,14,15,20,23,25,33,36,46,47,49,52,55,57,63]⟩,
   ⟨18,0x1b35e,[2,6,7,29,30,34,38,39,45,54,61]⟩,
   ⟨17,0x9d43,[7,10,15,18,23,39,47,50,55]⟩,
   ⟨16,0xe564,[2,18,34,50,55,63]⟩,
   ⟨16,0x3d3e,[0,6,16,30,38,54,62]⟩,
   ⟨16,0x45c2,[0,3,11,19,24,32,35,43,56,59]⟩,
   ⟨15,0x6c66,[1,10,18,25,33,42,50,58]⟩,
   ⟨15,0x26ba,[2,10,14,26,30,34,42,46,50,58,62]⟩,
   ⟨15,0x7a8a,[3,7,11,19,27,31,35,39,43,51,55,59]⟩,
   ⟨15,0xadb,[0,4,8,16,24,28,32,36,40,52,56,60]⟩]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
private theorem highPass : Canal.check 8 high highPath=true := by decide +kernel

private def low : Stage := ⟨25,0x18897c8,[0]⟩
private def lowPath : List Stage :=
  [⟨25,0xddf07d,[1,33]⟩,
   ⟨25,0x441884,[3,35,51]⟩,
   ⟨25,0x1ee2dce,[5,29,37,53]⟩,
   ⟨25,0x236473,[4,12,20,36,44,60]⟩,
   ⟨25,0x753e9c,[6,14,22,38,46,54,62]⟩,
   ⟨25,0x95c2e6,[3,11,19,35,43,51,59]⟩,
   ⟨25,0xf4663a,[5,9,25,29,37,41,53,57,61]⟩,
   ⟨25,0x16bb4a,[5,13,15,21,31,37,45,47,61,63]⟩,
   ⟨25,0x132897b,[1,5,13,17,21,33,37,45,49,53,61]⟩,
   ⟨25,0x1dedf08,[2,4,12,20,26,34,36,44,50,52,58,60]⟩,
   ⟨25,0x42419c,[6,7,10,15,23,30,38,39,42,47,54,55,63]⟩,
   ⟨24,0xe7e2e7,[3,6,19,22,35,38,51,54]⟩,
   ⟨24,0x383638,[4,10,18,28,36,42,50,52,58,60]⟩,
   ⟨24,0x4c534d,[6,11,14,22,27,31,38,43,46,59,62,63]⟩,
   ⟨23,0x76dd74,[2,7,18,23,39,50,55]⟩,
   ⟨23,0x124516,[6,8,16,30,38,40,48,56,62]⟩,
   ⟨23,0x3fedb3,[3,11,12,24,28,35,43,44,56,59,60]⟩,
   ⟨22,0x249c,[10,13,18,25,42,45,50]⟩,
   ⟨21,0x7fe6,[11,22,31,43,54,62]⟩,
   ⟨20,0x803a,[3,6,19,38,51]⟩,
   ⟨19,0x1c04a,[11,22,54,59]⟩,
   ⟨18,0x260fb,[19,38,51]⟩,
   ⟨18,0x3b108,[28,58,60]⟩,
   ⟨18,0x9b9c,[7,10,39]⟩,
   ⟨17,0x1e8e7,[19,51,54]⟩,
   ⟨17,0x2d38,[18,28,60]⟩,
   ⟨17,0x65cd,[6,31,38,63]⟩,
   ⟨16,0xbc74,[3,22,54]⟩,
   ⟨16,0x8696,[4,18,36,50]⟩,
   ⟨16,0xcaf3,[15,30,47,62,63]⟩,
   ⟨16,0x7a1c,[0,2,16,32,34,48]⟩,
   ⟨16,0x8b26,[0,7,24,32,39,48,55,56]⟩,
   ⟨16,0xd9fa,[1,8,13,16,25,33,40,45,49,56]⟩,
   ⟨16,0x4e0a,[2,13,14,20,25,26,29,34,36,45,46,50,52,57,61]⟩,
   ⟨15,0x731b,[7,10,15,23,30,39,42,45,47,61,63]⟩,
   ⟨15,0x1da8,[0,2,4,8,16,26,32,34,36,40,42,48,56,58]⟩,
   ⟨15,0x24ac,[0,7,11,12,14,24,28,32,39,43,44,46,48,55,56,60,62]⟩,
   ⟨14,0x3fa7,[1,7,13,18,25,33,34,39,45,49,50]⟩,
   ⟨14,0xb8,[2,8,14,20,26,30,34,36,40,46,50,52,54,56,62]⟩,
   ⟨14,0x18d,[3,7,11,12,19,22,28,31,35,39,43,44,51,54,55,60,62]⟩,
   ⟨13,0x2d4,[3,6,11,12,19,35,38,43,44,51,59]⟩,
   ⟨12,0x656,[11,12,19,22,43,44,51,54,59]⟩,
   ⟨11,0x3d3,[13,18,39,45,50,58]⟩,
   ⟨10,0x5c,[10,23,42,50,63]⟩]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
private theorem lowPass : block 8 low lowPath=true := by decide +kernel


def shell : Nat := 0x18897c8

def Plate (x : Row) (b : Int) :=
  Lower x b 8 ∧ Packet.Has x (b+1) 30 shell

def Clear (x : Row) (b : Int) := x (b+32)=false ∧ x (b+33)=false

theorem launch (p : Plate x b) (q : x (b+31)=true) (z : Clear x b) (n : Nat) :
    Canal.First x (b-41*↑n) (55+129*n) ∧ Canal.Pulse (run x (55+129*n)) (b-41*↑n) := by
  have l : high.holds x b := by
    refine ⟨8,by decide,?_⟩
    intro i hi
    change i<33 at hi
    by_cases h : i<30
    · rw [←p.2 i h]
      exact (show ∀j : Fin 30,(high.val 8).testBit j.val=shell.testBit j.val by
        decide +kernel) ⟨i,h⟩
    rcases (by omega : i=30 ∨ i=31 ∨ i=32) with u|u|u
    · rw [show b+1+↑i=b+31 by omega,q,u];decide +kernel
    · rw [show b+1+↑i=b+32 by omega,z.1,u];decide +kernel
    rw [show b+1+↑i=b+33 by omega,z.2,u];decide +kernel
  have a := verified p.1 l highPass
  exact deliver a.1 ⟨a.1.2.phase (by decide),a.2⟩ n

theorem lock (p : Plate x b) (q : x (b+31)=false) : Off x b := by
  apply dark p.1 _ lowPass
  refine ⟨0,by decide,?_⟩
  intro i hi
  change i<31 at hi
  by_cases h : i<30
  · exact p.2 i h
  rw [show b+1+↑i=b+31 by omega,q,show i=30 by omega]
  decide +kernel

theorem Plate.set (p : Plate x b) (v : Bool) :
    Plate (trial x (b+31) v) b ∧ trial x (b+31) v (b+31)=v := by
  refine ⟨⟨?_,?_⟩,by rw [trial,if_pos rfl]⟩
  · intro i
    rw [trial,if_neg (by omega),p.1]
  intro i hi
  rw [trial,if_neg (by omega),←p.2 i hi]

theorem Clear.set (z : Clear x b) (v : Bool) :
    Clear (trial x (b+31) v) b := by
  exact ⟨by rw [trial,if_neg (by omega),z.1],by rw [trial,if_neg (by omega),z.2]⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Pilot
