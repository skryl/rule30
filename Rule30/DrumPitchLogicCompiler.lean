import Rule30.DrumPitchLogicProgram

/-! Ten dark blocks implement every function from a two-bit register to itself. The table is indexed by the four promised outputs in input order 00, 01, 10, 11. Each hexadecimal digit selects one command triple, least significant first. -/
namespace Rule30.DrumPitch.Carry.Duplex.Socket.Logic
open Packet Plan.Packed
open Recurrent (frame frame_add frame_zero toggle)
open DrumMirror.Rail (Held copies check shift shifted)
open Two.Feedback.Control.Dense (safe)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def entryState (u : Data) : Label := [0,4,2,3][u.val]!
def readyState (u : Data) : Label := [4,0,2,3][u.val]!
def fullState (u : Data) : Label := [2,4,1,3][u.val]!

def recipe (a b c d : Data) := [
  [0x619242425d, 0x712262922d, 0x712192425d, 0x707112922d, 0x712192d243, 0x71226292d2, 0x7121926743, 0x732222227d, 0x712192427d, 0x712222325d, 0x71222292d2, 0x7421326743, 0x707232d243, 0x732222225d, 0x742223225d, 0x70711292d2],
  [0x712192d2d2, 0x712447629d, 0x71219267d2, 0x73289267d2, 0x7122272243, 0x7121ec272d, 0x712177222d, 0x732222b22d, 0x71222a9243, 0x712152629d, 0x7121524c32, 0x74a9674c32, 0x7321522243, 0x732152329d, 0x74c32217d2, 0x73222a92d2],
  [0x7121927243, 0x7121924a9d, 0x712522329d, 0x74213267d2, 0x7121924cbd, 0x71219222d2, 0x712152d29d, 0x74a94c8743, 0x712192572d, 0x712152222d, 0x71213272d2, 0x742158872d, 0x74217c3243, 0x74a967d222, 0x7422b2d29d, 0x74217ab2d2],
  [0x7071125243, 0x7322274c32, 0x7421324a9d, 0x707257129d, 0x7321922243, 0x73217722d2, 0x74a94cccc3, 0x732177129d, 0x7421324cbd, 0x74c3174c32, 0x74213222d2, 0x742132129d, 0x707112522d, 0x73222a772d, 0x742132b72d, 0x707122272d],
  [0x71211c272d, 0x7122629243, 0x71222a772d, 0x732222972d, 0x7124ac27d2, 0x712212d2d2, 0x7122274c32, 0x73215267d2, 0x712177129d, 0x7121922243, 0x71217722d2, 0x74a9d222bd, 0x732192629d, 0x7321772243, 0x74a94c3232, 0x7321924c32],
  [0x71222722d2, 0x712212d243, 0x712222225d, 0x7321526743, 0x712227222d, 0x202412672d, 0x211327222d, 0x217312922d, 0x712222227d, 0x211312d243, 0x21132722d2, 0x217422225d, 0x732282227d, 0x217482d243, 0x217422227d, 0x21731292d2],
  [0x71222a92d2, 0x7121522243, 0x712152329d, 0x74a967d232, 0x71289267d2, 0x211312d2d2, 0x2192d2629d, 0x2174274c32, 0x712222b22d, 0x2113629243, 0x211322672d, 0x21742a772d, 0x74c3176743, 0x2174172243, 0x217427629d, 0x217427d2d2],
  [0x73215222d2, 0x7321524cbd, 0x74a9d21743, 0x732152129d, 0x7321524a9d, 0x2173125243, 0x2222b24a9d, 0x222252129d, 0x74a9d22223, 0x2176922243, 0x21742a92d2, 0x217427d29d, 0x732152b72d, 0x2170429243, 0x217422b22d, 0x217032672d],
  [0x712177272d, 0x712152b72d, 0x712132572d, 0x74215c872d, 0x712152129d, 0x71215222d2, 0x7121524cbd, 0x74a9674cc3, 0x7125224a9d, 0x7121524a9d, 0x7121327243, 0x7422b24a9d, 0x742132329d, 0x74a9d232bd, 0x7421322243, 0x74217832d2],
  [0x7121924c32, 0x712192629d, 0x7121772243, 0x74a94c32bd, 0x712222972d, 0x211312672d, 0x2113272243, 0x217427672d, 0x71215267d2, 0x222417129d, 0x211322d2d2, 0x2174e227d2, 0x74a96767d2, 0x217432229d, 0x21742a9243, 0x21754cb2d2],
  [0x71236292d2, 0x712282227d, 0x712132427d, 0x74215a325d, 0x7121526743, 0x21136292d2, 0x211322d243, 0x217422327d, 0x712132425d, 0x211362922d, 0x117242425d, 0x132042922d, 0x74215a327d, 0x217422325d, 0x132032d243, 0x13204292d2],
  [0x74217c32d2, 0x74a94c3223, 0x7421583243, 0x742297129d, 0x74a94cccbd, 0x21741722d2, 0x217422b243, 0x217417129d, 0x7422b267d2, 0x2174a227d2, 0x132032d2d2, 0x1322d2629d, 0x74215c322d, 0x217482972d, 0x132042522d, 0x132007272d],
  [0x70711252d2, 0x732177222d, 0x742132222d, 0x7071129243, 0x732152629d, 0x7321524c32, 0x74a9674cbd, 0x73222a9243, 0x742132d29d, 0x74a94c3222, 0x74215832d2, 0x74217ab243, 0x732447629d, 0x73219267d2, 0x74254c32c3, 0x7072125243],
  [0x73219222d2, 0x732152d29d, 0x74a94c32c3, 0x7321924cbd, 0x732152222d, 0x217007272d, 0x217422972d, 0x217042522d, 0x74a967d2bd, 0x2174274cbd, 0x217422b2d2, 0x217427d243, 0x7321924a9d, 0x21c257129d, 0x21743227d2, 0x217032d2d2],
  [0x7421324c32, 0x74a9d28743, 0x742132629d, 0x7421783243, 0x74a9676743, 0x217427d2bd, 0x21742c329d, 0x21754cb243, 0x74217c322d, 0x217417222d, 0x132032672d, 0x1320429243, 0x742567d222, 0x21757267d2, 0x132417129d, 0x1322227243],
  [0x70721292d2, 0x7321926743, 0x74217a325d, 0x707392d243, 0x732222325d, 0x21704292d2, 0x2174322743, 0x217032d243, 0x74217a327d, 0x217482227d, 0x132127425d, 0x132222427d, 0x707212922d, 0x217042922d, 0x132222425d, 0x102412672d]][c.val+4*d.val]![a.val+4*b.val]!

def unpack : Nat → Nat → Ops
  | 0,_ => []
  | n+1,x => ⟨x%16,by omega⟩::unpack n (x/16)

def image (a b c d u : Data) := [a,b,c,d][u.val]!

abbrev Update := Data → Data

def compile (f : Update) := unpack 10 (recipe (f 0) (f 1) (f 2) (f 3))

theorem unpack_length (n x : Nat) : (unpack n x).length=n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [unpack,List.length_cons,ih]

theorem cost (f : Update) : (compile f).length=10 := unpack_length ..

set_option maxHeartbeats 30000000 in
theorem certificates : ∀ a b c d u,verify 0 (entryState (image a b c d u)) 0
    (unpack 10 (recipe a b c d)) (fullState u)=true := by decide +kernel

theorem lookup (f : Update) (u : Data) :
    verify 0 (entryState (f u)) 0 (compile f) (fullState u)=true := by
  have v := certificates (f 0) (f 1) (f 2) (f 3) u
  have z : image (f 0) (f 1) (f 2) (f 3) u=f u := by
    rcases (show u=0 ∨ u=1 ∨ u=2 ∨ u=3 from (by decide : ∀ i : Fin 4, i=0 ∨ i=1 ∨ i=2 ∨ i=3) u) with h|h|h|h <;> rw [h] <;> rfl
  rw [z] at v
  exact v

theorem packet : ∀u,word (entryState u)=entry u ∧ word (readyState u)=landing u := by decide +kernel

theorem update {x : Row} {ys : List Nat} {f : Update} {u : Data}
    (h : Held x (codes (compile f)++ys) 20 (word (fullState u))) :
    Held (stepBy x 10) ys 20 (entry (f u)) ∧ Trace x 0 10 0 := by
  have z := execute h (lookup f u)
  rw [cost,(packet _).1] at z
  exact z

end Rule30.DrumPitch.Carry.Duplex.Socket.Logic
