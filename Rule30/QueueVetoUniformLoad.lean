import Rule30.QueueVetoTraceResult

/-! A single geometry, clock origin and schedule per width.
Only the physical gate inputs vary. The installer uses no source
tape, source age, pop count, tap search or answer bit. -/
namespace Rule30.QueueVeto.Frontier.Uniform
open Rotor.Front.Pair.Compass hiding bit
open Queue.Tower.Sentry.Canal hiding first
open Queue.Fast (Clock Top)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Binary (age elapsed body parse State Move)
open Ruler (frame)
open Pulse (Word)
open Copper.Pad (program first second)
open CyclicScan
open Parity (bit odd total)
open Repetition

def epoch (n : Nat) := 2^(length n+1)
def launch (n : Nat) := 7*power n-epoch n-ready n
def arrival (n : Nat) := 15*power n-epoch n
def reportAt (n : Nat) := arrival n+(72+129*links n)
def hubAt (n : Nat) := Copper.port (cut n) (arrival n)
def shift (n : Nat) := hubAt n-41*↑(links n)
def top (n : Nat) := crown n-shift n
def extraLinks (n : Nat) := 13-(4+(links n-arrival n))%13
def bottom (n : Nat) : Int := -41*↑(extraLinks n)
def span (n : Nat) := (top n-bottom n).toNat

variable (w : Word) (b : Bool)

def prepare := Copper.stitch (train w b) (train w b) (crown w.length) (launch w.length)
def line := Copper.plug (prepare w b) (cut w.length) (arrival w.length)
def boot := Copper.place (line w b) (shift w.length)

def encode : Encoding where
  left := Queue.Tower.Sentry.Canal.wall
  right := ⟨[false],by decide⟩
  start u := bottom u.tail.length+1
  data u := List.ofFn fun i : Fin (span u.tail.length) =>
    boot u.tail (u.headD false) (bottom u.tail.length+1+↑i.val)

theorem enough (n : Nat) : arrival n<links n := by
  have s : 0<power n := Nat.two_pow_pos _
  unfold arrival links
  omega

theorem plate : Coupler.Panel (run (line w b) (arrival w.length)) (hubAt w.length) :=
  (Copper.fit ..).1

theorem upper (i : Int) (l : crown w.length≤i) : line w b i=train w b i := by
  have a := (geometry w.length).2.2
  rw [line,Copper.plug,Copper.upper _ _ _ _ _ (by unfold cut;omega),prepare,Copper.upper _ _ _ _ _ l]

theorem left : Lower (boot w b) (bottom w.length) 0 := by
  have q := Copper.rewound (plate w b).1
  have h := (Coupler.downstream q (links w.length-arrival w.length+extraLinks w.length)).phase
    (u:=0) (by unfold extraLinks;omega)
  have := enough w.length
  intro i
  rw [boot,Copper.place,show shift w.length+(bottom w.length-↑i)=
    hubAt w.length-41*↑(arrival w.length)-41*↑(links w.length-arrival w.length+
      extraLinks w.length:Nat)-↑i by unfold bottom shift;omega,h]

theorem right (i : Int) (l : top w.length<i) : boot w b i=false := by
  unfold top at l
  rw [boot,Copper.place,upper _ _ _ (by omega),train,
    if_neg (by unfold crown at l;omega),if_neg (by unfold crown at l;omega),
    decide_eq_false (by omega)]

theorem installed (u : Word) : encode.row u=boot u.tail (u.headD false) := by
  funext i
  rw [Encoding.row]
  dsimp only [encode]
  generalize u.tail=v
  generalize u.headD false=a
  by_cases h : i≤bottom v.length
  · rw [if_pos (by omega),wall_read]
    have z := left v a (bottom v.length+1-i-1).toNat
    rw [show bottom v.length-↑(bottom v.length+1-i-1).toNat=i by omega] at z
    exact z.symm
  rw [if_neg (by omega)]
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn,
      show bottom v.length+1+↑(i-(bottom v.length+1)).toNat=i by omega]
  rename_i g
  simp only [List.length_ofFn,span] at g
  rw [right _ _ i (by omega)]
  simp [Period.read]

end Rule30.QueueVeto.Frontier.Uniform
